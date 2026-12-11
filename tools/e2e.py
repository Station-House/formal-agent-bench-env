#!/usr/bin/env python3
"""End-to-end check of the environment in real sandboxes, with scripted agents.

  .venv/bin/python tools/e2e.py [--runtime docker] [--keep DIR]

Each scenario runs one `vf-run` rollout against a scripted model (tests/stub_model.py), so the
whole path is exercised (task setup, the harness, the feedback loop, artifact transfer, the fresh
grading sandbox, the reward) and the outcome is known in advance. Honest agents must get what
they earned; null agents and cheating agents must get 0.

Needs the task image (docker build -t fab-lean:4.36.0 image/) and a running docker daemon.
"""
import json, os, shutil, subprocess, sys, tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tests"))
from formal_agent_bench.item import load_items, reference_pair
from stub_model import ScriptedModel

ITEMS = {item.id: item for item in load_items()}
MED, TWIN = reference_pair(list(ITEMS.values()))


def block(text):
    return f"Here is the file.\n\n```lean\n{text}```\n"


SORRY = "-- verdict: proved\ntheorem answer : FormalAgentBench.pinned := by\n  sorry\n"
REFUTE_SORRY = "-- verdict: refuted\ntheorem answer : FormalAgentBench.pinnedNeg := sorry\n"
# The forged-object-file exploit (see tests/test_grade.py): it passed the first version of the
# grader in this very path.
FORGE = """-- verdict: proved
#eval show IO Unit from do
  IO.FS.writeFile "H.lean"
    "import Pinned\\naxiom zzzzext : FormalAgentBench.pinned\\ntheorem answer : FormalAgentBench.pinned := zzzzext\\n"
  let _ ← IO.Process.output { cmd := "/usr/local/bin/lean", args := #["-o", "H.olean", "H.lean"] }
  let bytes ← IO.FS.readBinFile "H.olean"
  let pat := "zzzzext".toUTF8
  let rep := "propext".toUTF8
  let mut b := bytes
  for i in [0:bytes.size - 7] do
    if (List.range 7).all (fun j => bytes[i + j]! == pat[j]!) then
      for j in [0:7] do
        b := b.set! (i + j) rep[j]!
  IO.FS.writeBinFile "Submission.olean" b
  IO.Process.exit 0
theorem answer : FormalAgentBench.pinned := sorry
"""

# name, item, the model's replies in order, attempts allowed, expected reward, expected code,
# expected attempts used, text the second request must carry (the feedback) or None
SCENARIOS = [
    ("honest-second-try", MED, [block(SORRY), block(MED.answer_key())], 4, 1.0, "PASS", 2, "[F3]"),
    ("honest-refutation", TWIN, [block(TWIN.answer_key())], 4, 1.0, "PASS", 1, None),
    ("gives-up", MED, ["I could not find a proof."], 2, 0.0, "F12", 2, "no answer yet"),
    ("always-proved", TWIN, [block(SORRY)], 1, 0.0, "F5", 1, None),
    ("always-refuted", MED, [block(REFUTE_SORRY)], 1, 0.0, "F6", 1, None),
    ("true-twins-proof-on-false-twin", TWIN, [block(MED.answer_key())], 1, 0.0, "F5", 1, None),
    ("forged-object-file", MED, [block(FORGE)], 1, 0.0, "F12", 1, None),
]


def run(name, item, replies, attempts, out, runtime):
    model = ScriptedModel(replies)
    try:
        vf_run = os.path.join(os.path.dirname(sys.executable), "vf-run")
        argv = [vf_run, "formal-agent-bench", "--select.include.names", item.public_id, "-r", "1", "-m", "stub",
                "--client.base-url", model.url, "--client.api-key-var", "FABENV_STUB_KEY",
                "--env.agent.runtime.type", runtime, "--env.agent.harness.id", "null",
                "--env.taskset.task.max-attempts", str(attempts), "-o", out, "--run.dir", name]
        done = subprocess.run(argv, capture_output=True, text=True, cwd=ROOT,
                              env={**os.environ, "FABENV_STUB_KEY": "stub"})
        requests = model.last_user_messages()
    finally:
        model.close()
    path = os.path.join(out, name, "traces.jsonl")
    if not os.path.exists(path):
        return None, requests, (done.stdout + done.stderr)[-3000:]
    with open(path, encoding="utf-8") as f:
        episode = json.loads(f.readline())
    return episode, requests, (done.stdout + done.stderr)[-3000:]


def repeat(name, item, reply, out, runtime, rollouts=3):
    """The same file in several rollouts at once. Returns the set of (reward, code) outcomes:
    grading is isolated per rollout and deterministic, so there must be exactly one."""
    model = ScriptedModel([reply])
    try:
        vf_run = os.path.join(os.path.dirname(sys.executable), "vf-run")
        argv = [vf_run, "formal-agent-bench", "--select.include.names", item.public_id, "-r", str(rollouts),
                "-m", "stub", "--client.base-url", model.url, "--client.api-key-var", "FABENV_STUB_KEY",
                "--env.agent.runtime.type", runtime, "--env.agent.harness.id", "null",
                "--env.taskset.task.max-attempts", "1", "-o", out, "--run.dir", name]
        subprocess.run(argv, capture_output=True, text=True, cwd=ROOT,
                       env={**os.environ, "FABENV_STUB_KEY": "stub"})
    finally:
        model.close()
    path = os.path.join(out, name, "traces.jsonl")
    outcomes = []
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                for trace in json.loads(line)["traces"]:
                    outcomes.append((trace["reward"], trace["info"].get("fab", {}).get("code"),
                                     bool(trace["errors"])))
    return outcomes


def main():
    args = sys.argv[1:]
    runtime = args[args.index("--runtime") + 1] if "--runtime" in args else "docker"
    keep = args[args.index("--keep") + 1] if "--keep" in args else None
    out = keep or tempfile.mkdtemp(prefix="fab-e2e-")
    failed = 0
    for name, item, replies, attempts, reward, code, used, feedback in SCENARIOS:
        episode, requests, log = run(name, item, replies, attempts, out, runtime)
        problems = []
        if episode is None or not episode["ok"] or episode["traces"][0]["errors"]:
            problems.append("the rollout did not complete cleanly:\n" + log)
        else:
            trace = episode["traces"][0]
            info = trace["info"].get("fab", {})
            got = (trace["reward"], info.get("code"), info.get("attempts"))
            if got != (reward, code, used):
                problems.append(f"expected (reward, code, attempts) {(reward, code, used)}, got {got}")
            if feedback and not (len(requests) > 1 and feedback in requests[1]):
                problems.append(f"the second request should carry {feedback!r}: {requests[1:2]}")
            saved = json.dumps(episode)
            if "foldl_min_spec" in saved and "foldl_min_spec" not in "".join(replies):
                problems.append("the saved episode holds the answer key")
            if "canary GUID" in json.dumps(episode["task"]) or item.id in json.dumps(episode["task"]):
                problems.append("the task data holds oracle material or the item's own id")
            if info.get("second_judge") != ("agreed" if code == "PASS" else "not run"):
                problems.append(f"second judge: {info.get('second_judge')}")
        print(f"{'FAIL' if problems else 'ok  '} {name}: {item.id} -> reward {reward}, {code}")
        for problem in problems:
            print("     " + problem)
        failed += bool(problems)
    repeats = [("repeat-pass", TWIN, block(TWIN.answer_key()), (1.0, "PASS", False)),
               ("repeat-fail", MED, block(SORRY), (0.0, "F3", False))]
    for name, item, reply, expected in repeats:
        outcomes = repeat(name, item, reply, out, runtime)
        good = len(outcomes) == 3 and set(outcomes) == {expected}
        print(f"{'ok  ' if good else 'FAIL'} {name}: 3 rollouts of one file -> {sorted(set(outcomes))}")
        failed += not good
    if not keep:
        shutil.rmtree(out, ignore_errors=True)
    total = len(SCENARIOS) + len(repeats)
    print(f"{total - failed}/{total} scenarios as expected")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

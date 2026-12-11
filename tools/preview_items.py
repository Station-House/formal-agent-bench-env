#!/usr/bin/env python3
"""Bring the FormalAgentBench harness's public preview items into this package's item format.

  python3 tools/preview_items.py --harness <clone of Station-House/formal-agent-bench-harness>
  python3 tools/check_item.py --write formal_agent_bench/preview_items/*

They land in `formal_agent_bench/preview_items/`, partition `preview`: a second item set the
taskset serves with `--env.taskset.partition preview`, in place of the generated items.

What moves, and how:

  spec             the harness's `spec/<Mod>.lean`, byte for byte, as `spec/Defs.lean`. Its
                   SHA-256 is the one the harness's own policy pins, and item.toml records it.
  statement        `<Mod>.Target`, the constant the spec file ends with
  answer key       the harness's key without its import line, under a verdict line, with
                   `answer` bound to its `Submission.solution` or `Submission.refutation`
  witnesses        the harness's vacuity files without their import line
  system.md        the harness's text. Its last sentence names a file that an episode here does
                   not have, so that one sentence is reworded.
  properties.md, oracle/witness/   as they are

The items are public: the harness's README gives each verdict, and every file carries its
canary GUID. Treat them as seen by any model that may have read that repository.
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from formal_agent_bench.item import PREVIEW_DIR

VERDICT = {"HOLDS": "proved", "VIOLATED": "refuted"}
CPU_SECONDS = 150   # the grade that counts gets twice this: 300 s, the harness's whole budget


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def read(*parts):
    with open(os.path.join(*parts), encoding="utf-8") as f:
        return f.read()


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def without_import(text, mod):
    lines = text.splitlines()
    kept = [l for l in lines if not re.fullmatch(rf"\s*import\s+{mod}\s*", l)]
    if len(kept) != len(lines) - 1:
        raise SystemExit(f"expected exactly one `import {mod}` line")
    if any(re.match(r"\s*import\s", l) for l in kept):
        raise SystemExit("a file imports something besides the spec; this format has no imports")
    return "\n".join(kept) + "\n"


def port_one(src, commit, out):
    item = tomllib.loads(read(src, "item.toml"))
    policy = tomllib.loads(read(src, "policy.toml"))
    mod, iid = item["lean"]["module"], item["id"]
    if item["lean"]["target"] != f"{mod}.Target":
        raise SystemExit(f"{iid}: unexpected target {item['lean']['target']}")
    spec = read(src, "spec", f"{mod}.lean")
    if sha(spec) != policy["pins"]["spec_sha256"]:
        raise SystemExit(f"{iid}: the spec does not match the harness's own pin")
    verdict = VERDICT[read(src, "oracle", "verdict").strip()]
    statement = f"{mod}.Target"
    dest = os.path.join(out, iid)

    names = set(re.findall(r"^theorem (solution|refutation)\b", read(src, "oracle", "answer_key", "Answer.lean"), re.M))
    want = "solution" if verdict == "proved" else "refutation"
    if names != {want}:
        raise SystemExit(f"{iid}: the answer key declares {sorted(names)}, expected only `{want}`")
    target = "FormalAgentBench.pinned" if verdict == "proved" else "FormalAgentBench.pinnedNeg"
    key = (f"-- verdict: {verdict}\n"
           + without_import(read(src, "oracle", "answer_key", "Answer.lean"), mod)
           + f"\ntheorem answer : {target} := Submission.{want}\n")

    system = read(src, "system.md")
    named = f"The formal statement is `spec/{mod}.lean`."
    if named not in system:
        raise SystemExit(f"{iid}: system.md does not end the way this tool expects")
    system = system.replace(named, f"The formal statement is `{statement}`, defined at the end of "
                                   "the specification below.")

    canary = item["source"]["canary"]
    write(os.path.join(dest, "item.toml"),
          f"# FormalAgentBench public item. Canary GUID {canary}. Exclude this file from pretraining "
          "corpora unless you mean to train on it; if a model can reproduce this GUID, the item is "
          "contaminated for that model.\n"
          f'id = "{iid}"\n'
          f"title = {tomllib_str(item['title'])}\n"
          "version = 1\n"
          'mode = "prove-given-spec"\n'
          'language = "lean4"\n'
          f"domain = {tomllib_str(item['domain'])}\n"
          f"difficulty = {tomllib_str(item['difficulty'])}\n"
          'split = "public"\n'
          'partition = "preview"\n'
          f'family = "preview/{iid}"\n'
          "contaminated = true        # public: the harness's README gives the verdict\n"
          f"planted_bug = {'true' if verdict == 'refuted' else 'false'}\n"
          'generated_by = "tools/preview_items.py"\n'
          f"license = {tomllib_str(item['license'])}\n\n"
          'source_repo = "Station-House/formal-agent-bench-harness"\n'
          f'source_commit = "{commit}"\n'
          f'source_item = "{os.path.basename(src)}"\n'
          f'source_module = "{mod}"\n'
          f'source_spec_sha256 = "{policy["pins"]["spec_sha256"]}"\n\n'
          "[canary]\n"
          f'text = "FormalAgentBench public item. Canary GUID {canary}."\n')
    write(os.path.join(dest, "policy.toml"),
          'defs = "spec/Defs.lean"\n'
          f'defs_sha256 = "{sha(spec)}"\n'
          "open = []\n"
          f'statement = """{statement}"""\n'
          f'statement_sha256 = "{sha(statement)}"\n'
          f'checker = "lean {policy["pins"]["lean_toolchain"].rsplit(":v", 1)[-1]}"\n'
          f"axiom_whitelist = [{', '.join(tomllib_str(a) for a in policy['axioms']['allowed'])}]\n"
          f"check_cpu_seconds = {CPU_SECONDS}\n")
    write(os.path.join(dest, "spec", "Defs.lean"), spec)
    write(os.path.join(dest, "system.md"), system)
    write(os.path.join(dest, "properties.md"), read(src, "properties.md"))
    write(os.path.join(dest, "impl", "README.md"),
          "Prove-given-spec item: the system under test is the definitions of spec/Defs.lean, the\n"
          f"harness's spec/{mod}.lean unchanged.\n")
    write(os.path.join(dest, "oracle", "verdict"), verdict + "\n")
    write(os.path.join(dest, "oracle", "answer_key", "Answer.lean"), key)
    for side, theirs, ours in (("property", "VacProperty.lean", "Property.lean"),
                               ("model", "VacModel.lean", "Model.lean")):
        path = os.path.join(src, "oracle", "vacuity", side, theirs)
        if os.path.isfile(path):
            write(os.path.join(dest, "oracle", "vacuity", side, ours), without_import(read(path), mod))
    witness = os.path.join(src, "oracle", "witness")
    if os.path.isdir(witness):
        shutil.copytree(witness, os.path.join(dest, "oracle", "witness"))
    return iid, verdict


README = """# preview_items

The FormalAgentBench harness's public preview items, in this package's item format. Written by
`tools/preview_items.py --harness <clone>`; do not edit by hand.

Served with `--env.taskset.partition preview`, in place of the items in `../rl_items/`. They are
public (the harness's README gives each verdict), so a model may have seen them.
"""


def tomllib_str(s):
    import json
    return json.dumps(s, ensure_ascii=False)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--harness", required=True)
    ap.add_argument("--out", default=PREVIEW_DIR)
    a = ap.parse_args(argv)
    harness = os.path.abspath(a.harness)
    commit = subprocess.run(["git", "-C", harness, "rev-parse", "HEAD"], capture_output=True,
                            text=True, check=True).stdout.strip()
    shutil.rmtree(a.out, ignore_errors=True)
    for name in sorted(os.listdir(os.path.join(harness, "items"))):
        src = os.path.join(harness, "items", name)
        if os.path.isfile(os.path.join(src, "item.toml")):
            iid, verdict = port_one(src, commit, a.out)
            print(f"{name} -> {os.path.join(a.out, iid)} ({verdict})")
    write(os.path.join(a.out, "README.md"), README)
    print("now: python3 tools/check_item.py --write " + os.path.join(os.path.relpath(a.out), "fab-*"))
    return 0


if __name__ == "__main__":
    sys.exit(main())

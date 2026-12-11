#!/usr/bin/env python3
"""Check FormalAgentBench items on this machine: pinned hashes, the answer key, the vacuity witnesses.

  tools/check_item.py [--write] [--probe] [--repeat N] [--jobs N] [ITEM_DIR ...]
                                                    (default: every item in the package)

--write     regenerate question.md and oracle/answer_key/answer.md from the item's parts.
--probe     try one-line automation on the statement and on its negation. An item a single
            tactic settles is not hard, and one whose wrong verdict a tactic "proves" is broken.
--repeat N  grade the answer key N more times: the verdict must not depend on the run.
"""
import os, sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("FABENV_ORACLE_READABLE", "ok")  # only the items' own answer keys are graded here
from formal_agent_bench import grade
from formal_agent_bench.item import Item, load_items
from formal_agent_bench.local import base_dir, verify
from make_items import TACTICS, probe as probe_dir
from formal_agent_bench.prompt import question



def question_md(item):
    return (f"# {item.id}\n\n{question(item)}\n\nSubmit a Lean file whose first line is "
            "`-- verdict: proved` or `-- verdict: refuted` and which defines `theorem answer` "
            "with the statement (proved) or its negation (refuted) as its type. The Lean kernel "
            "re-checks it; `answer` may rest only on the axioms "
            f"{', '.join(sorted(item.axiom_whitelist))}.\n")


def answer_md(item):
    return (f"# Answer: {item.id}\n\n**Verdict:** {item.verdict}\n\n## Answer key "
            f"(machine-checked)\n```lean\n{item.answer_key().rstrip()}\n```\n")


def probe(item):
    """One-line attempts at each verdict. Returns (tactics that settle the oracle's verdict,
    tactics that settle the opposite one). The generator's probe, so the two always agree."""
    return probe_dir(item.path)


def check(item, write, do_probe=False, repeat=0):
    """Check one item. Returns (ok, the lines to print)."""
    ok, lines = True, []
    say = lines.append
    res = verify(item, item.answer_key())
    say(f"  answer key: {res.code} (verdict {res.verdict}; axioms {', '.join(res.axioms) or 'none'})")
    ok &= res.passed
    if not res.passed:
        say(f"    {res.feedback} {res.detail}")
    if repeat:
        codes = [verify(item, item.answer_key()).code for _ in range(repeat)]
        say(f"  answer key, {repeat} more runs: {' '.join(codes)}")
        ok &= set(codes) == {"PASS"}
    for side in ("property", "model"):
        d = os.path.join(item.path, "oracle", "vacuity", side)
        for fn in sorted(os.listdir(d)) if os.path.isdir(d) else []:
            with open(os.path.join(d, fn), encoding="utf-8") as f:
                rep = grade.check_module(base_dir(item), f.read(), item.opens,
                                         item.axiom_whitelist, item.cpu_seconds)
            say(f"  vacuity/{side}/{fn}: {rep['code']}")
            ok &= rep["code"] == "OK"
            if rep["code"] != "OK":
                say(f"    {rep['feedback']} {rep['detail']}")
    if do_probe:
        easy, wrong = probe(item)
        say(f"  one-line probe ({len(TACTICS)} tactics per verdict): "
              + (f"the oracle's verdict falls to `{'`, `'.join(easy)}`" if easy else "none settles it"))
        if wrong:
            say(f"  BROKEN: the opposite verdict checks with `{'`, `'.join(wrong)}`")
            ok = False
    for rel, text in (("question.md", question_md(item)),
                      (os.path.join("oracle", "answer_key", "answer.md"), answer_md(item))):
        path = os.path.join(item.path, rel)
        if write:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        elif not os.path.exists(path) or open(path, encoding="utf-8").read() != text:
            say(f"  {rel}: stale (run with --write)")
            ok = False
    return ok, lines


if __name__ == "__main__":
    args = sys.argv[1:]
    repeat = int(args.pop(args.index("--repeat") + 1)) if "--repeat" in args else 0
    jobs = int(args.pop(args.index("--jobs") + 1)) if "--jobs" in args else 1
    flags = {a for a in args if a.startswith("--")}
    items = [Item(a) for a in args if not a.startswith("--")] or load_items()
    print(f"Lean {grade.toolchain()[2]}, sandbox: {grade.sandbox_mode()}")
    for part in ("train", "eval", "preview"):
        verdicts = [item.verdict for item in items if item.partition == part]
        if verdicts:
            top = max(verdicts.count(v) for v in set(verdicts)) / len(verdicts)
            families = len({item.family for item in items if item.partition == part})
            print(f"{part}: {len(verdicts)} items in {families} families, {verdicts.count('proved')} proved "
                  f"and {verdicts.count('refuted')} refuted (always claiming one verdict gets the "
                  f"verdict right on at most {top:.0%})")
    allok, failed = True, []
    with ThreadPoolExecutor(jobs) as pool:
        results = pool.map(lambda item: check(item, "--write" in flags, "--probe" in flags, repeat), items)
        for item, (ok, lines) in zip(items, results):
            print(item.id)
            print("\n".join(lines))
            allok &= ok
            if not ok:
                failed.append(item.id)
    print(f"{len(items) - len(failed)}/{len(items)} items pass" + (f"; failed: {', '.join(failed)}" if failed else ""))
    sys.exit(0 if allok else 1)

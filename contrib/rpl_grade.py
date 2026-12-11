#!/usr/bin/env python3
"""Drop-in replacement for the `tools/grade.py` of the earlier RPL items repository.

  grade.py ITEM_DIR SUBMISSION.lean     grade a submission
  grade.py --check-oracle ITEM_DIR...   check the answer keys and vacuity witnesses

The grader this replaces compiled the submission and the check in one file and read the axioms
from Lean's output, so a submission could print the line it was looking for: a five-line file
using `sorryAx` got PASS. This one hands the work to this environment's grader (compile, export
as data, kernel check, then Lean's own judge and a second kernel), which reads nothing a
submission prints.

It needs the `formal_agent_bench` package: installed, or in the directory $FABENV_HOME names. If
it can't find it, it stops. It never falls back to the old check.

A submission is the same as before: `-- verdict: proved` or `-- verdict: refuted` on the first
line, and `theorem answer` with the statement or its negation as its type.
"""
import os, sys

home = os.environ.get("FABENV_HOME")
if home and os.path.isdir(os.path.join(home, "formal_agent_bench")):
    sys.path.insert(0, home)
try:
    from formal_agent_bench import grade
    from formal_agent_bench.item import Item
    from formal_agent_bench.local import base_dir, verify
except ImportError:
    sys.exit("grade.py: the formal_agent_bench package is not installed and $FABENV_HOME does "
             "not point at a checkout of it. Nothing was graded.")


def check_oracle(item_dir):
    item = Item(item_dir)
    result = verify(item, item.answer_key())
    print(f"  answer key: {result.code} ({result.feedback.splitlines()[0] if result.feedback else ''})")
    ok = result.passed
    for side in ("property", "model"):
        d = os.path.join(item.path, "oracle", "vacuity", side)
        for name in sorted(os.listdir(d)) if os.path.isdir(d) else []:
            with open(os.path.join(d, name), encoding="utf-8") as f:
                rep = grade.check_module(base_dir(item), f.read(), item.opens,
                                         item.axiom_whitelist, item.cpu_seconds)
            print(f"  vacuity/{side}/{name}: {'ok' if rep['code'] == 'OK' else 'FAIL ' + rep['feedback']}")
            ok &= rep["code"] == "OK"
    return ok


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "--check-oracle":
        allok = True
        for item_dir in sys.argv[2:]:
            print(os.path.basename(item_dir.rstrip("/")))
            allok &= check_oracle(item_dir)
        sys.exit(0 if allok else 1)
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    text, why = grade.read_submission(sys.argv[2])
    result = verify(Item(sys.argv[1]), text if text is not None else "")
    print(result.code)
    print(result.feedback if text is not None else why)
    if result.infra_error:
        print(result.detail, file=sys.stderr)
        sys.exit(2)
    sys.exit(0 if result.passed else 1)

#!/usr/bin/env python3
"""Does a file that only just fits the CPU limit get the same verdict every time?

  tools/timing_edge.py [LIMIT_SECONDS [GRADED_SECONDS]]      (default 20 and 20)

It pads a valid proof with a counting loop, finds by bisection how much padding the limit
allows, and grades files on both sides of that edge several times. CPU time is not exact, and
on a busy machine it stretches, so at the edge the same file passes on one run and times out on
the next. That is why the check behind the reward gets twice the budget the agent is told
(`Item.graded_cpu_seconds`): run it with `20 40` to see the same files pass every time.
"""
import os, shutil, sys, tempfile, time

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tests"))
from formal_agent_bench import grade
from formal_agent_bench.item import Item
from formal_agent_bench.local import base_dir
from test_grade import make_item

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 20
GRADED = int(sys.argv[2]) if len(sys.argv) > 2 else LIMIT
tmp = tempfile.mkdtemp(prefix="fab-edge-")
item = Item(make_item(tmp, "edge", "f 3 = 6", "proved", cpu=LIMIT))
base = base_dir(item)


def submission(n):
    return ("-- verdict: proved\n"
            "partial def spin (n acc : Nat) : Nat := if n == 0 then acc else spin (n - 1) (acc + 1)\n"
            f"#eval spin {n} 0\n"
            "theorem answer : f 3 = 6 := rfl\n")


def run(n, cpu):
    t = time.time()
    rep = grade.check(base, submission(n), item.opens, item.axiom_whitelist, cpu)
    return rep["code"], time.time() - t


# two points give the padding loop's speed without guessing the fixed cost of a check
_, a = run(20_000_000, 600)
_, b = run(120_000_000, 600)
rate = 100_000_000 / (b - a)
print(f"padding loop: about {rate/1e6:.1f}M iterations per second")
lo, hi = 1_000_000, int(rate * LIMIT * 1.5)   # lo passes (checked below); hi is far past the limit
assert run(lo, LIMIT)[0] == 'OK'
for _ in range(9):                       # bisect to the amount of padding where the limit bites
    mid = (lo + hi) // 2
    if run(mid, LIMIT)[0] == "OK":
        lo = mid
    else:
        hi = mid
print(f"bisection: passed once with {lo/rate:.2f}s of padding, failed once with {hi/rate:.2f}s")
for label, n in (("3% under", int(lo * 0.97)), ("the padding that passed once", lo),
                 ("the padding that failed once", hi), ("3% over", int(hi * 1.03))):
    codes = [run(n, LIMIT)[0] for _ in range(6)]
    graded = [run(n, GRADED)[0] for _ in range(3)] if GRADED != LIMIT else []
    print(f"{label}: at {LIMIT}s {codes}" + (f"; at {GRADED}s {graded}" if graded else ""))
shutil.rmtree(tmp, ignore_errors=True)

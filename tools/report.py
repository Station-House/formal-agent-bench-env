#!/usr/bin/env python3
"""Summarise `vf-run` results with honest error bars.

  tools/report.py RUN_DIR [RUN_DIR ...]      (directories holding traces.jsonl)

Items made from one theorem (a true item and its false twins) are not independent, and neither
are repeated rollouts of one item. So the interval is a bootstrap over families: resample whole
families, recompute the mean. With few families the interval is wide, and that is the point.
Rollouts whose grading errored are counted and left out, never scored.

Read `verdict_correct` against the label balance that `tools/check_item.py` prints: it is what
an agent that always claims one verdict would get.
"""
import json, os, random, sys
from collections import defaultdict


def load(run_dirs):
    rows = []
    for run in run_dirs:
        path = run if run.endswith(".jsonl") else os.path.join(run, "traces.jsonl")
        with open(path, encoding="utf-8") as f:
            for line in f:
                episode = json.loads(line)
                for trace in episode["traces"]:
                    data = trace["task"]["data"]
                    info = trace["info"].get("fab", {})
                    rows.append({"family": data.get("family") or data.get("item"),
                                 "partition": data.get("partition", "train"),
                                 "errored": bool(trace["errors"]), "reward": trace["reward"],
                                 "code": info.get("code"), "verdict": info.get("verdict"),
                                 "metrics": trace.get("metrics", {})})
    return rows


def interval(by_family, draws=10_000, seed=0):
    """Mean reward and a 95% bootstrap interval over families."""
    families = sorted(by_family)
    mean = lambda fams: (sum(sum(by_family[f]) for f in fams) / max(1, sum(len(by_family[f]) for f in fams)))
    rng = random.Random(seed)
    means = sorted(mean([rng.choice(families) for _ in families]) for _ in range(draws))
    return mean(families), means[int(0.025 * draws)], means[int(0.975 * draws)]


def main(run_dirs):
    rows = load(run_dirs)
    for partition in ("train", "eval", "preview"):
        part = [r for r in rows if r["partition"] == partition]
        if not part:
            continue
        scored = [r for r in part if not r["errored"]]
        by_family = defaultdict(list)
        for r in scored:
            by_family[r["family"]].append(r["reward"])
        mean, low, high = interval(by_family)
        print(f"{partition}: {len(scored)} scored rollouts over {len(by_family)} families "
              f"({len(part) - len(scored)} errored and left out)")
        if len(by_family) < 5:  # resampling a handful of families says nothing
            print(f"  proved (reward)     {mean:.3f}   (too few families for an interval)")
        else:
            print(f"  proved (reward)     {mean:.3f}   95% interval over families [{low:.3f}, {high:.3f}]")
        for name in ("verdict_correct", "compiles", "no_answer", "banned_axiom", "wrong_statement", "grader_crash"):
            values = [r["metrics"][name] for r in scored if name in r["metrics"]]
            if values:
                print(f"  {name:<19} {sum(values) / len(values):.3f}")
        codes = defaultdict(int)
        for r in scored:
            codes[r["code"]] += 1
        print("  codes               " + ", ".join(f"{c}: {n}" for c, n in sorted(codes.items(), key=lambda x: -x[1])))
        # Refuting a false statement takes a counterexample; proving a true one takes a proof.
        # A policy can earn a good share of the reward on refutations alone, so show the split.
        passed = [r["verdict"] for r in scored if r["code"] == "PASS"]
        print(f"  passes by verdict   proved: {passed.count('proved')}, refuted: {passed.count('refuted')}")
    return 0


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))

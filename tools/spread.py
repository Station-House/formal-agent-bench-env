#!/usr/bin/env python3
"""How much is there to learn from in a run, and did a later run really do better?

  tools/spread.py RUN [RUN ...]                     what a group-based trainer would see
  tools/spread.py RUN ... --baseline RUN [RUN ...]  each item against itself, before and after

RUN is a `vf-run` output directory (holding traces.jsonl) or a .jsonl of rollouts, one object a
line with `item` (public id), `reward`, and optionally `code`, `errored`, `timeout`
(`tools/sample.py` writes these).

A trainer such as GRPO compares the rollouts of one item with each other. Where they all score
the same there is nothing to compare, however good the average looks. So this counts, per item,
how its rollouts split, and the share of groups of k that would hold both a pass and a failure.

With `--baseline`, a gain is counted only item by item: pooled averages move when rollouts land
on easier items, and a model rerun against itself disagrees more than one expects. Give the same
model's two runs as RUN and `--baseline` to see that noise.

The oracle's verdict per item comes from the items on this machine; nothing here goes to an agent.
"""
import argparse, json, math, os, random, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def load(runs):
    """Rollouts as dicts: item, family, partition, reward, errored, code, timeout."""
    rows = []
    for run in runs:
        path = run if run.endswith(".jsonl") else os.path.join(run, "traces.jsonl")
        with open(path, encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                obj = json.loads(line)
                if "traces" not in obj:           # one rollout a line
                    rows.append({"family": obj.get("family") or obj["item"],
                                 "partition": obj.get("partition", "train"),
                                 "errored": bool(obj.get("errored")), "code": obj.get("code"),
                                 "timeout": bool(obj.get("timeout")), **{k: obj[k] for k in ("item", "reward")}})
                    continue
                for trace in obj["traces"]:
                    data = trace["task"]["data"]
                    info = trace["info"].get("fab", {})
                    rows.append({"item": data["item"], "family": data.get("family") or data["item"],
                                 "partition": data.get("partition", "train"),
                                 "errored": bool(trace["errors"]), "reward": trace["reward"],
                                 "code": info.get("code"),
                                 "timeout": bool(trace.get("is_timeout")) or info.get("checker_code") == "F13"})
    return rows


def oracle():
    """{public id: 'proved' | 'refuted'} for the items in this checkout."""
    try:
        from formal_agent_bench.item import load_items
        return {item.public_id: item.verdict
                for item in load_items() + load_items(partition="preview")}
    except Exception:
        return {}


def by_item(rows):
    out = defaultdict(list)
    for r in rows:
        if not r["errored"]:
            out[r["item"]].append(r)
    return out


def spread_share(rewards, k):
    """The share of groups of k, drawn from these rollouts without repeats, whose rewards are
    not all the same. None when there are fewer than k rollouts."""
    n = len(rewards)
    if n < k:
        return None
    same = sum(math.comb(c, k) for c in Counter(rewards).values())
    return 1 - same / math.comb(n, k)


def rewarded_failures(items):
    """Among items with both passes and failures: failing rollouts that score above their
    item's mean. With a pass/fail reward this is 0 by construction; with any partial credit it
    is the number to watch."""
    above = total = 0
    for rollouts in items.values():
        passed = [r for r in rollouts if r["code"] == "PASS"]
        failed = [r for r in rollouts if r["code"] != "PASS"]
        if passed and failed:
            mean = sum(r["reward"] for r in rollouts) / len(rollouts)
            total += len(failed)
            above += sum(r["reward"] > mean for r in failed)
    return above, total


def describe(rows, sizes=(4, 8, 16), out=print):
    verdicts = oracle()
    errored = sum(r["errored"] for r in rows)
    items = by_item(rows)
    if not items:
        out("no scored rollouts")
        return
    counts = sorted(len(v) for v in items.values())
    scored = [r for v in items.values() for r in v]
    rate = sum(r["reward"] for r in scored) / len(scored)
    out(f"{len(scored)} scored rollouts on {len(items)} items "
        f"({counts[0]} to {counts[-1]} an item; {errored} errored and left out)")
    out(f"mean reward {rate:.3f}")

    def split(group, label):
        never = sum(all(r["reward"] == 0 for r in v) for v in group.values())
        always = sum(all(r["reward"] == 1 for r in v) for v in group.values())
        out(f"  {label:<18} {len(group):>3} items: never passed {never}, always passed {always}, "
            f"mixed {len(group) - never - always}")

    out("items by outcome")
    split(items, "all")
    for partition in ("train", "eval", "preview"):
        part = {i: v for i, v in items.items() if v[0]["partition"] == partition}
        if part and len(part) < len(items):
            split(part, partition)
    for verdict, label in (("proved", "true statements"), ("refuted", "false statements")):
        part = {i: v for i, v in items.items() if verdicts.get(i) == verdict}
        if part:
            split(part, label)

    out("share of groups with anything to compare (both outcomes present)")
    for k in sizes:
        shares = [spread_share([r["reward"] for r in v], k) for v in items.values()]
        shares = [s for s in shares if s is not None]
        if not shares:
            continue
        even = 1 - rate ** k - (1 - rate) ** k
        out(f"  groups of {k:<2}  {sum(shares) / len(shares):6.1%} of groups "
            f"(on {len(shares)} items; it would be {even:.1%} if every item passed at the mean rate)")

    failed = [r for r in scored if r["code"] != "PASS"]
    if failed and any(r["code"] for r in failed):
        codes = Counter(r["code"] for r in failed)
        out("failures by code   " + ", ".join(f"{c}: {n}" for c, n in codes.most_common()))
        fmt, late = codes.get("F12", 0), sum(r["timeout"] or r["code"] == "F13" for r in failed)
        out(f"  malformed (F12) {fmt / len(failed):.1%} of failures, timeouts {late / len(failed):.1%}")
    above, total = rewarded_failures(items)
    if total:
        out(f"failing rollouts scoring above their item's mean: {above} of {total}")


def sign_test(wins, losses):
    """Two-sided exact p-value for `wins` against `losses` under a fair coin."""
    n = wins + losses
    if n == 0:
        return 1.0
    tail = sum(math.comb(n, i) for i in range(min(wins, losses) + 1)) / 2 ** n
    return min(1.0, 2 * tail)


def compare(rows, base, out=print, draws=10_000, seed=0):
    new, old = by_item(rows), by_item(base)
    shared = sorted(set(new) & set(old))
    out(f"{len(shared)} items in both runs ({len(set(new) ^ set(old))} in only one, left out)")
    mean = lambda v: sum(r["reward"] for r in v) / len(v)
    for partition in ("train", "eval", "preview"):
        ids = [i for i in shared if new[i][0]["partition"] == partition]
        if not ids:
            continue
        diffs = {i: mean(new[i]) - mean(old[i]) for i in ids}
        up, down = sum(d > 0 for d in diffs.values()), sum(d < 0 for d in diffs.values())
        fam = defaultdict(list)
        for i in ids:
            fam[new[i][0]["family"]].append(diffs[i])
        fdiff = {f: sum(d) / len(d) for f, d in fam.items()}
        fup, fdown = sum(d > 0 for d in fdiff.values()), sum(d < 0 for d in fdiff.values())
        rng, families = random.Random(seed), sorted(fam)
        boots = sorted(sum(x for f in pick for x in fam[f]) / max(1, sum(len(fam[f]) for f in pick))
                       for pick in ([rng.choice(families) for _ in families] for _ in range(draws)))
        avg = sum(diffs.values()) / len(diffs)
        out(f"{partition}: {len(ids)} items, {len(fam)} families")
        out(f"  mean reward        {sum(mean(old[i]) for i in ids) / len(ids):.3f} -> "
            f"{sum(mean(new[i]) for i in ids) / len(ids):.3f}")
        out(f"  per-item change    {avg:+.3f}   95% interval over families "
            f"[{boots[int(0.025 * draws)]:+.3f}, {boots[int(0.975 * draws)]:+.3f}]")
        out(f"  items              {up} better, {down} worse, {len(ids) - up - down} the same")
        out(f"  families           {fup} better, {fdown} worse (sign test p = {sign_test(fup, fdown):.3f})")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("runs", nargs="+")
    ap.add_argument("--baseline", nargs="+")
    ap.add_argument("--sizes", default="4,8,16", help="group sizes to report")
    a = ap.parse_args(argv)
    rows = load(a.runs)
    describe(rows, tuple(int(k) for k in a.sizes.split(",")))
    if a.baseline:
        print("\nagainst the baseline, item by item")
        compare(rows, load(a.baseline))
    return 0


if __name__ == "__main__":
    sys.exit(main())

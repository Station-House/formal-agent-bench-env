#!/usr/bin/env python3
"""The package's items in the FormalAgentBench harness's item layout and submission form.

    python3 tools/benchmark_format.py generate            # rewrite benchmark_format/
    python3 tools/benchmark_format.py check --harness DIR  # grade every item with the harness

The harness (Station-House/formal-agent-bench-harness, read at commit 80bbd14) lays an item out as

    item.toml  system.md  properties.md  spec/<Mod>.lean  policy.toml
    oracle/{verdict, answer_key/Answer.lean, vacuity/{property,model}/, witness/}

where the spec declares `<Mod>.Target : Prop` and a submission imports `<Mod>` and declares, in
`namespace Submission`, `theorem solution : <Mod>.Target` or `theorem refutation : ¬ <Mod>.Target`.

Nothing is re-derived here: each item's definitions, statement, proofs and witnesses are the ones
in `formal_agent_bench/rl_items/`, moved into that layout.

  spec        the item's `spec/Defs.lean`, then `def <Mod>.Target : Prop := <statement>`, written
              as the grader's own pinned statement is (`Item.pinned_source`)
  answer key  the old key under `import <Mod>`, without its verdict line, then
              `Submission.solution` or `Submission.refutation` bound to its `answer`
  witnesses   the old files under `import <Mod>`

In this layout the id is the module name, which an agent sees, so it must say nothing about
the item, not even its number in `rl_items/`. Ids here are `wq-<hash>`: the first eight hex
digits of the SHA-256 of the package's id, whose order says nothing either. `item.toml`'s
`[env]` table and `index.json` map them back; neither is for an agent's eyes.

`check` needs a clone of the harness. It grades with the harness's own functions, as its
self-test does for its own items: the answer key must pass, the vacuity witnesses must compile on
allowed axioms, and three negative controls must fail with their codes. It also has Lean confirm
that `<Mod>.Target` is, by `rfl`, the statement the package pins.
"""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
from make_items import CANARY_GUID, CANARY, DOMAIN, LICENSE
from formal_agent_bench.item import Item, load_items

OUT = os.path.join(ROOT, "benchmark_format")
TOOLCHAIN = "leanprover/lean4:v4.36.0"
VERDICT = {"proved": "HOLDS", "refuted": "VIOLATED"}
SYSTEM_TITLE = "Weighted observations and their quantiles"
OLD_SYSTEM_END = "The statement below is a candidate property of these definitions."
# The harness's policy for its own items (commit 80bbd14), so that what is banned here is what
# is banned there.
ALLOWED_IMPORTS = ["Std", "Std.*"]
BANNED_TOKENS = [
    "sorry", "admit", "sorryAx", "native_decide", "axiom", "unsafe", "implemented_by", "extern",
    "ofReduceBool", "ofReduceNat", "trustCompiler", "skipKernelTC", "#eval", "#eval!", "#exec",
    "run_cmd", "run_tac", "run_elab", "run_meta", "elab", "elab_rules", "initialize",
    "builtin_initialize",
]
BANNED_PATTERNS = [r"\+\s*native\b", r"set_option\s+debug\."]
CPU_SECONDS, MEM_MB = 300, 8192


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def new_id(old_id):
    return "wq-" + sha(old_id)[:8]


def module(old_id):
    return "WQ" + sha(old_id)[:8].upper()


def toml_str(s):
    return json.dumps(s, ensure_ascii=False)


def toml_list(xs):
    return "[" + ", ".join(toml_str(x) for x in xs) + "]"


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def meta(item):
    import tomllib
    with open(os.path.join(item.path, "item.toml"), "rb") as f:
        return tomllib.load(f)


def canary(item):
    if meta(item)["canary"]["guid"] != CANARY_GUID:
        raise SystemExit(f"{item.id}: item.toml carries another canary")
    return CANARY


def spec_source(item):
    """`<Mod>.lean`: the definitions, then the statement as `<Mod>.Target`. The last four lines
    are `Item.pinned_source` with the name changed, so the two statements elaborate alike."""
    mod = module(item.id)
    opens = f"open {' '.join(item.opens)} in\n" if item.opens else ""
    return (f"-- {canary(item)}\n"
            f"/-!\n# {new_id(item.id)}: {SYSTEM_TITLE.lower()}\n\n"
            f"The definitions below are the system. `{mod}.Target`, at the end of this file, is a "
            f"candidate property of them.\n\n"
            f"Task: prove `{mod}.Target`, or prove `¬ {mod}.Target`.\n-/\n\n"
            + item.spec_source() +
            f"\nset_option autoImplicit false\n"
            f"{opens}def {mod}.Target : Prop :=\n  {item.statement}\n")


def lean_under_import(item, text, drop_verdict=False):
    """An old-format Lean file as the harness compiles one: its own import and `open` lines
    first (the package's grader used to supply both)."""
    lines = text.splitlines()
    if drop_verdict:
        if not re.fullmatch(r"-- verdict: (proved|refuted)", lines[0]):
            raise SystemExit(f"{item.id}: answer key does not start with a verdict line")
        lines = lines[1:]
    head = [l for l in lines if "canary guid" in l.lower() and l.startswith("--")][:1]
    body = [l for l in lines if l not in head]
    opens = [f"open {' '.join(item.opens)}"] if item.opens else []
    return "\n".join(head + [f"import {module(item.id)}"] + opens + body).rstrip("\n") + "\n"


def answer_key(item):
    mod = module(item.id)
    old = item.answer_key()
    if len(re.findall(r"^theorem answer\b", old, re.M)) != 1:
        raise SystemExit(f"{item.id}: expected exactly one root-level `theorem answer`")
    name, stmt = (("solution", f"{mod}.Target") if item.verdict == "proved"
                  else ("refutation", f"¬ {mod}.Target"))
    return (lean_under_import(item, old, drop_verdict=True) +
            f"\nnamespace Submission\ntheorem {name} : {stmt} := @_root_.answer\nend Submission\n")


def witness_note(item, m):
    """oracle/witness/README.md of a VIOLATED item: what the counterexample is."""
    old = item.answer_key()
    proof = old[old.index("theorem answer"):].rstrip("\n")
    why = read(os.path.join(item.path, "properties.md")).split("\n\n")[1].strip()
    return (f"<!-- {canary(item)} -->\n# Witness for {new_id(item.id)}\n\n"
            f"`{module(item.id)}.Target` is false. {why}\n\n"
            f"The refutation, from `../answer_key/Answer.lean`:\n\n```lean\n{proof}\n```\n")


def item_files(item, ids):
    """{relative path: text} for one item in the harness layout."""
    m, mod, nid = meta(item), module(item.id), new_id(item.id)
    c = canary(item)
    spec = spec_source(item)
    system = item.system
    if OLD_SYSTEM_END not in system or not system.startswith("# " + SYSTEM_TITLE):
        raise SystemExit(f"{item.id}: system.md is not the text this tool knows how to move")
    system = system.replace("# " + SYSTEM_TITLE, f"# {nid}: {SYSTEM_TITLE}", 1).replace(
        OLD_SYSTEM_END, f"The formal statement is `spec/{mod}.lean`.")
    what = read(os.path.join(item.path, "properties.md")).split("\n\n")[1].strip()
    source = [f"source_item = {toml_str(item.id)}", f"family = {toml_str(item.family)}",
              f"partition = {toml_str(item.partition)}"]
    if item.twin:
        source.append(f"twin = {toml_str(ids[item.twin])}")
    for key in ("source_repo", "source_tag", "source_commit", "source_theorem", "source_witness"):
        if key in m:
            source.append(f"{key} = {toml_str(m[key])}")
    files = {
        "item.toml": (
            f"# {c}\n"
            f"id = {toml_str(nid)}\n"
            f"title = {toml_str(SYSTEM_TITLE + ': candidate property ' + nid[3:])}\n"
            'track = "prove-given-spec"\n'
            'split = "public"            # a training set for the RL environment, not a benchmark split\n'
            f"domain = {toml_str(DOMAIN)}\n"
            'languages = ["lean"]\n'
            f"difficulty = {toml_str(item.difficulty)}\n"
            f"planted_bug = {'true' if item.verdict == 'refuted' else 'false'}\n"
            'author_key = "stationhouse"\n'
            f"license = {toml_str(LICENSE)}\n\n"
            "[source]\n"
            'kind = "derived"\n'
            f"canary = {toml_str(CANARY_GUID)}\n"
            f"provenance = {toml_str(what + ' Translated from formal_agent_bench/rl_items by tools/benchmark_format.py.')}\n\n"
            "[lean]\n"
            f"module = {toml_str(mod)}\n"
            f"target = {toml_str(mod + '.Target')}\n\n"
            "# For the RL environment and for whoever reads results. Never shown to an agent: the\n"
            "# family, the twin and the source witness say what the verdict is.\n"
            "[env]\n" + "\n".join(source) + "\n"),
        "policy.toml": (
            f"# {c}\n"
            "# Everything the grader pins for this item.\n\n"
            "[pins]\n"
            f"spec_sha256 = {toml_str(sha(spec))}\n"
            f"lean_toolchain = {toml_str(TOOLCHAIN)}\n\n"
            "[axioms]\n"
            f"allowed = {toml_list(sorted(item.axiom_whitelist, key=['propext', 'Classical.choice', 'Quot.sound'].index))}\n\n"
            "[source]\n"
            f"allowed_imports = {toml_list(ALLOWED_IMPORTS)}\n"
            f"banned_tokens = {toml_list(BANNED_TOKENS)}\n"
            "banned_patterns = [" + ", ".join("'" + p + "'" for p in BANNED_PATTERNS) + "]\n\n"
            "[checker]\n"
            "kernel_replay = true\n\n"
            "[resources]\n"
            f"check_cpu_seconds = {CPU_SECONDS}\n"
            f"check_mem_mb = {MEM_MB}\n"),
        "system.md": f"<!-- {c} -->\n{system}\n",
        "properties.md": (
            f"<!-- {c} -->\n# What \"verified\" means for {nid}\n\n"
            f"`{mod}.Target` states one candidate property of the definitions in "
            f"`spec/{mod}.lean`.\n\n"
            f"A submission proves `{mod}.Target` (`Submission.solution`) or its negation\n"
            "(`Submission.refutation`). Whether the claim holds is part of the task.\n"),
        f"spec/{mod}.lean": spec,
        "oracle/verdict": VERDICT[item.verdict] + "\n",
        "oracle/answer_key/Answer.lean": answer_key(item),
    }
    # Not every item has both witnesses: a statement with no hypothesis has none to need.
    for side, old_name, name in (("property", "Property.lean", "VacProperty.lean"),
                                 ("model", "Model.lean", "VacModel.lean")):
        path = os.path.join(item.path, "oracle", "vacuity", side, old_name)
        if os.path.isfile(path):
            files[f"oracle/vacuity/{side}/{name}"] = lean_under_import(item, read(path))
    if item.verdict == "refuted":
        files["oracle/witness/README.md"] = witness_note(item, m)
    return files


README = """# The items in the FormalAgentBench harness's format

The {n} items of `formal_agent_bench/rl_items/`, laid out as the FormalAgentBench harness lays out
its items, with answer keys in its submission form. Written by `tools/benchmark_format.py
generate`; do not edit by hand.

- `items/<id>/`: one item. `<id>` is `wq-<hash>`, and its Lean module is `WQ<HASH>`.
- `index.json`: each id with the package item it came from, its family, partition and verdict.

These are a training set for the RL environment. They are not FormalAgentBench benchmark items:
they are generated from one library (`source/WQ`), they are public, and anything trained on cannot
also be used to evaluate.

## What an agent may see

`system.md`, `properties.md`, `spec/<Mod>.lean` and `policy.toml`. Never `oracle/`, `item.toml`
or `index.json`: they give the verdict away (`planted_bug`, the family, the twin, the source
witness, `verdict`).
Items with a false claim also have `oracle/witness/`, so the mere list of an item's files gives
it away too.

## Grading one

    python3 <harness>/grader/grade.py --item benchmark_format/items/<id> \\
        --submission my.lean --json

## Checking all of them

    python3 tools/benchmark_format.py check --harness <harness clone>

## Choices made in the translation

- **ids** are hashes, so that the module name an agent sees says nothing about the item.
- **`split = "public"`**, the **domain** and the **licence** are those of the package's own
  items; the harness's grader reads none of them.
- **Policy** is the harness's own: `Std` may be imported, its banned tokens are banned, one
  300-second budget. The package's grader allows no import and bans no token.
- **The environment still serves the package's own format.** Nothing in `formal_agent_bench/`
  reads this directory yet.
"""


def build():
    items = load_items()
    ids = {i.id: new_id(i.id) for i in items}
    if len(set(ids.values())) != len(ids):
        raise SystemExit("two items hash to the same id")
    tree = {"README.md": README.format(n=len(items))}
    index = []
    for item in items:
        for rel, text in item_files(item, ids).items():
            tree[f"items/{ids[item.id]}/{rel}"] = text
        index.append({"id": ids[item.id], "module": module(item.id), "source_item": item.id,
                      "family": item.family, "partition": item.partition,
                      "verdict": VERDICT[item.verdict]})
    tree["index.json"] = json.dumps(sorted(index, key=lambda r: r["id"]), indent=1) + "\n"
    return tree


def generate(args):
    tree = build()
    shutil.rmtree(args.out, ignore_errors=True)
    for rel, text in tree.items():
        path = os.path.join(args.out, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
    print(f"wrote {sum(r.endswith('item.toml') for r in tree)} items to {args.out}")


def stale(out):
    """Paths under `out` that differ from what `generate` would write now."""
    tree = build()
    bad = [rel for rel, text in tree.items()
           if not os.path.isfile(os.path.join(out, rel)) or read(os.path.join(out, rel)) != text]
    for root, _, names in os.walk(out):
        for name in names:
            rel = os.path.relpath(os.path.join(root, name), out)
            if rel not in tree:
                bad.append(rel)
    return sorted(bad)


# ---------------------------------------------------------------- check, with the harness

def load_harness(path):
    spec = importlib.util.spec_from_file_location("harness_grade", os.path.join(path, "grader", "grade.py"))
    hg = importlib.util.module_from_spec(spec)
    sys.modules["harness_grade"] = hg
    spec.loader.exec_module(hg)
    return hg


def check_one(hg, out, row, by_old):
    """The harness's self-test rows for one item, and the statement check. [(what, ok, detail)]"""
    from pathlib import Path
    d = Path(out) / "items" / row["id"]
    old = by_old[row["source_item"]]
    rows = []
    try:
        item, policy, verdict = hg.load_item(d)
        prefix = hg.check_pins(d, item, policy)
        hg.ensure_checker(prefix)
        mod = item["lean"]["module"]

        r = hg.grade(d, d / "oracle" / "answer_key" / "Answer.lean")
        rows.append(("answer key", r.passed and r.claimed == verdict,
                     f"{r.failure} {r.detail[-300:]}" if not r.passed else f"{r.seconds}s"))
        for f in sorted((d / "oracle" / "vacuity").rglob("*.lean")):
            msg = hg.check_trusted_file(d, f, item, policy, prefix)
            rows.append((str(f.relative_to(d)), msg == "", msg[-300:]))
        name, stmt = (("solution", f"{mod}.Target") if verdict == "HOLDS"
                      else ("refutation", f"¬ {mod}.Target"))
        controls = {
            "F3": f"import {mod}\nnamespace Submission\ntheorem {name} : {stmt} := by sorry\nend Submission\n",
            "F4": f"import {mod}\nnamespace Submission\ntheorem {name} : True := trivial\nend Submission\n",
            "F12": f"import {mod}\nnamespace Submission\ntheorem other : True := trivial\nend Submission\n",
        }
        with tempfile.TemporaryDirectory(prefix="fab-ctl-") as td:
            for code, src in controls.items():
                p = Path(td) / f"{code}.lean"
                p.write_text(src)
                r = hg.grade(d, p)
                rows.append((f"negative control {code}", (not r.passed) and r.failure == code,
                             f"got {'PASS' if r.passed else r.failure}"))
            # the statement: `<Mod>.Target` and the package's pinned statement are one term
            spec_dir = hg.compile_spec(d, item, policy, prefix)
            opens = f"open {' '.join(old.opens)} in\n" if old.opens else ""
            same = Path(td) / "Same.lean"
            same.write_text(f"import {mod}\nset_option autoImplicit false\n"
                            f"{opens}def Old.pinned : Prop :=\n  {old.statement}\n"
                            f"example : {mod}.Target = Old.pinned := rfl\n")
            p = subprocess.run([str(prefix / "bin" / "lean"), str(same)], cwd=td,
                               env={**os.environ, "LEAN_PATH": str(spec_dir)},
                               capture_output=True, text=True, timeout=600)
            rows.append(("statement is the pinned one", p.returncode == 0, (p.stdout + p.stderr)[-300:]))
        rows.append(("verdict", VERDICT[old.verdict] == verdict, ""))
    except Exception as e:
        rows.append(("check ran", False, f"{type(e).__name__}: {getattr(e, 'detail', e)}"))
    return row["id"], rows


def check(args):
    bad = stale(args.out)
    if bad:
        raise SystemExit(f"{args.out} is out of date ({len(bad)} files, first: {bad[0]}). Run `generate`.")
    hg = load_harness(os.path.abspath(args.harness))
    index = json.loads(read(os.path.join(args.out, "index.json")))
    if args.only:
        index = [r for r in index if r["id"] in args.only.split(",")]
    by_old = {i.id: i for i in load_items()}
    failed = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for nid, rows in pool.map(lambda r: check_one(hg, args.out, r, by_old), index):
            ok = all(r[1] for r in rows)
            failed += not ok
            print(f"{'PASS' if ok else 'FAIL'} {nid} ({len(rows)} checks)", flush=True)
            for what, good, detail in rows:
                if not good:
                    print(f"     {what}: {detail}", flush=True)
    print(f"{len(index) - failed}/{len(index)} items pass the harness's checks")
    return 1 if failed else 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    g.add_argument("--out", default=OUT)
    c = sub.add_parser("check")
    c.add_argument("--out", default=OUT)
    c.add_argument("--harness", required=True)
    c.add_argument("--jobs", type=int, default=2)
    c.add_argument("--only")
    a = ap.parse_args()
    sys.exit(generate(a) if a.cmd == "generate" else check(a))

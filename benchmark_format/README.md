# The items in the FormalAgentBench harness's format

The 56 items of `formal_agent_bench/rl_items/`, laid out as the FormalAgentBench harness lays out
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

    python3 <harness>/grader/grade.py --item benchmark_format/items/<id> \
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

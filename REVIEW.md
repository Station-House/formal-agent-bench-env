# Review status of the items

What has been checked, by what, and what still needs a person. Machines can show that a statement
is the library's and that an answer is a proof. They cannot show that an English sentence
describes the Lean. A person has to sign that.

## Checked by machine, on every item (56 of 56 pass)

| Claim | How it is checked | Tool |
|---|---|---|
| The answer key proves the item's verdict | Compiled, exported, replayed in the kernel, then judged again by `lake comparator` with Lean's external checker and nanoda | `tools/check_item.py` |
| The spec's definitions are the library's, unchanged | Each declaration is looked up, as text, in `source/WQ`, whose file hashes are pinned in `item.toml` | `tools/make_items.py check` |
| A true item's statement is the library theorem's | The statement is Lean's own printing of the theorem's type, and each is proved from the other | `tools/make_items.py check` |
| A false twin's statement is the one the witness files refute | Compared with the type of the witness (`T.drop_h`) | `tools/make_items.py check` |
| The hypotheses can hold together, and each is needed | The `.wit` and `.drop_*` witnesses in `source/WQ/Witness`, replayed in the kernel | `tools/check_item.py` |
| No one-line tactic settles the opposite verdict; an item one settles is labelled `easy` | Twelve tactics tried on the statement and on its negation, some with every definition unfolded | `tools/make_items.py generate` |
| Every item with hypotheses has both vacuity witnesses, and every witness in `source/WQ/Witness` checks | The generator stops on a witness that doesn't; the files are looked for | `tools/make_items.py generate`, `tests/test_items.py` |
| Task data names no theorem | The task's family is an opaque id; the readable one is only in the graded trace | `tests/test_taskset.py` |
| Nothing a task carries says which verdict is right | Prompts, task data, starter file and ids are compared across each true/false pair | `tests/test_items.py`, `tests/test_taskset.py` |
| No `train` oracle file proves or names an `eval` theorem | Every file under a `train` item's `oracle/` is searched for the `eval` families' theorem names | `tests/test_items.py` |
| Every item carries the FormalAgentBench public canary | Looked for in `item.toml`, `policy.toml`, `properties.md` and the answer key | `tests/test_items.py` |

Nothing in any item was typed by hand: the statement, spec and answer key all come out of
`source/WQ` through `tools/make_items.py`.

## Written by hand

`source/WQ` itself, and the shared context paragraph (`CONTEXT` in `tools/make_items.py`, shown
with every item). The library's proofs are machine-checked; its definitions' doc comments and
the context paragraph are prose, and need a person.

## Still needs a person

1. **The shared context paragraph.** Does each sentence describe the Lean definitions correctly,
   and does it stay neutral about verdicts?
2. **The `eval` choice** (`EVAL` in `tools/make_items.py`): monotonicity under raising one
   value, permutation invariance and the raise lemmas are kept for evaluation; the median bounds,
   the general quantile facts and the list lemmas are trained on. They share one spec, so `eval`
   results measure transfer to unseen statements about familiar definitions, not to unfamiliar
   systems. Every item here is public; none is part of FormalAgentBench's held-out set.
3. **The verdict shows in a statement's shape.** A false twin is its theorem minus a hypothesis,
   so guessing the verdict from the number of hypotheses is right on 37 of the 56 items (66%),
   against 55% for always claiming one verdict. Hypothesis-free statements are the weak spot:
   11 of the 17 are false. Is that acceptable for what the set is used for? Lowering it further
   needs false statements that keep their hypotheses (hand-written mutants, each reviewed) or
   more true statements without any.
4. **Difficulty is barely measured.** The labels come from proof length. One small pilot
   (2026-12-10, on the item set before this rebuild: `qwen2.5:7b`, one reply per sample and no
   feedback turns, 45 graded samples on 12 items) passed nothing: every sampled item failed every
   time, so a group-based trainer would have had nothing to compare. That is one model and a
   floor, not a full episode. Run `tools/sample.py` and `tools/spread.py` with the model to be
   trained before training.
5. **The preview items** (`formal_agent_bench/preview_items/`) are the FormalAgentBench
   harness's, ported by `tools/preview_items.py`. Their specs are byte for byte the harness's
   and their answer keys pass here. One sentence of each `system.md` was reworded to fit an
   episode. Their review is the harness's own; nothing here adds to it.

## Decided by the CTO (2026-12-10)

- **What the library covers.** General weighted-quantile facts only; the CTO confirmed the
  scope.
- **Planted-bug share.** The benchmark's rule of 20–30% planted bugs per split does not apply to
  this set, which is a proof of life and balances verdicts on purpose (25 of 56 refuted). It
  applies to the benchmark's own splits.

## Not done

An independent adversarial pass over the grader (a second model attacking it with real
submissions) has not been completed. The exploit tests in `tests/test_grade.py` are the author's
own. Two flaws the author's own probes found are fixed and tested: the grader, running as root,
wrote a file through a link a submission had planted; and files a submission left behind could
fill the disk, so that the grader failed in place of scoring 0.

A comparison with the FormalAgentBench harness's grader on its four public items (2026-12-10,
161 submissions through both) found one more flaw here, since fixed and tested: on macOS a
submission's compile-time code could read a file's size and presence, and the oracle's verdict
file has a different size for each verdict.

| Reviewer | Date | What was read | Signed |
|---|---|---|---|
| | | | |

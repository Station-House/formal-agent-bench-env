# formal-agent-bench-env

FormalAgentBench as a reinforcement-learning
environment for Prime Intellect's [verifiers](https://github.com/PrimeIntellect-ai/verifiers) (v1
API, `verifiers>=0.5.0`). A task gives a model a pinned Lean 4 specification and a statement about
it. The model decides whether the statement holds and proves its verdict. The reward is 1 when the
Lean kernel accepts that proof, and 0 otherwise.

It ships 56 items generated from a small Lean library of weighted-quantile facts
(`source/WQ`, Lean core only): 31 true statements and 25 false ones, in 31 families.
Every item is part of FormalAgentBench's public split (`split = "public"`, `contaminated = true`).

## The items

The package ships two item sets, each in a folder of its own:

| Folder | What | Items | Selected with |
|---|---|---|---|
| `formal_agent_bench/rl_items/` | generated here from `source/WQ` | 56 (`train` 39, `eval` 17) | `--env.taskset.partition all` (default), `train`, `eval` |
| `formal_agent_bench/preview_items/` | the FormalAgentBench harness's public preview items, ported | 4 | `--env.taskset.partition preview` |

The rest of this section is about the first; the second has [its own](#the-benchmarks-preview-items-as-an-alternate-set).

The library defines weighted observations (`Entry`: a source, a weight and an integer value),
their total weight `mass`, the weight `massLe t` at or below a value, the weighted lower
`quantile` at any fraction and the `median`. Some sources may be untrustworthy: `good ok xs` keeps
the entries of the sources `ok` accepts and `bad ok xs` the rest. Its theorems are standard
robust-statistics facts about these definitions, proved in Lean core.

Each family comes from one library theorem `T`:

| Item | Statement | Answer key |
|---|---|---|
| true | `T`'s own statement, as Lean prints it from the compiled library | the library lemmas `T`'s proof uses, then `answer := T` |
| false twin | `T` without one of its hypotheses | the refutation `T.drop_h` from `source/WQ/Witness` |

For example, `median_box` (if the untrusted entries weigh less than the trusted ones, the weighted
median lies within the range of the trusted values) gives a true item:

```lean
∀ (ok : Nat → Bool) (xs : List Entry) {m : Int},
  mass (bad ok xs) < mass (good ok xs) →
    median xs = some m → (∃ e, e ∈ good ok xs ∧ e.v ≤ m) ∧ ∃ e, e ∈ good ok xs ∧ m ≤ e.v
```

and a false twin without one of its hypotheses. A theorem has a false candidate for each
hypothesis whose removal the witness files refute. A candidate is not shipped when it is
degenerate: when the dropped hypothesis is the one that binds an output (`median xs = some m`),
so that any value refutes what is left; when the statement no longer uses one of its variables;
or when only a list of total weight 0 refutes it. Such candidates stay as vacuity witnesses.
Which of the remaining 27 ship (25 do) is chosen over the whole set, as described below.

An answer key carries only the lemmas its own proof uses, directly or through other lemmas. So
no `train` oracle file proves, or even names, an `eval` theorem (`tests/test_items.py` checks
this); a key may still carry lemmas that other `train` families state.

All items share one spec (the definitions of `source/WQ/Entry.lean` and `source/WQ/Quantile.lean`)
and one context paragraph. Within a family the items differ only in the statement. So a policy
that always claims one verdict, or that has memorised the true theorems, is right about the
verdict little more than half the time and proves nothing.

Ten theorems have no false twin that ships, so they stand alone: most have no hypotheses at
all, and for the rest every candidate is degenerate. They are kept on purpose: without them
almost every hypothesis-free statement in the set would be false.

**The verdict still shows in a statement's shape.** A false twin is a theorem minus a hypothesis,
so false statements tend to have fewer hypotheses (counted as the `→` outside brackets, so not
the one in `(ok : Nat → Bool)`). The generator chooses the false twins to even that out: for
each number of hypotheses it aims for as many false statements as true ones. It can't get all
the way, because a theorem with one hypothesis has only a hypothesis-free twin. Guessing the
verdict from the number of hypotheses is right on 37 of the 56 items (66%). Knowing the verdict
earns nothing without the proof, but it is not the 55% that always claiming one verdict gets.
Read `verdict_correct` against 0.66, and see REVIEW.md.

| | Families | Items | Proved | Refuted |
|---|---|---|---|---|
| `train` | 22 | 39 | 22 | 17 |
| `eval` | 9 | 17 | 9 | 8 |

Whole families are kept for evaluation, so no theorem is on both sides: monotonicity under
raising one value, permutation invariance and the raise lemmas are in `eval`; the median bounds,
the general quantile facts and the list lemmas are trained on. Both sides are about the same
definitions, so `eval` results measure transfer to unseen statements, not to unfamiliar systems.
Select with `--env.taskset.partition train|eval|all` (default `all`); `preview` selects a
different set, [below](#the-benchmarks-preview-items-as-an-alternate-set). These partitions are
for training; FormalAgentBench's held-out set is a different thing, and none of it is in this
package.

Item ids (`fab-wq-NNN`) are numbered in an order fixed by a hash, so an id says nothing about an
item's verdict or family.

Difficulty labels: 7 easy, 39 medium and 10 hard. The generator tries twelve one-line tactics on
each statement and on its negation, some with every definition unfolded: an item one of them
settles is `easy`, and one where a tactic settles the opposite verdict is dropped (none is).
Otherwise true statements with long proofs are `hard` and the rest `medium`. Since
`Classical.choice` is allowed, core's `List.min?_eq_some_iff` gives short proofs of the quantile
basics. The labels are not measured pass rates: no model has been run across the set yet, so
nothing here says which items a given policy can solve.

Each item directory follows SPEC §18.5 of the public
[research-provenance-ledger](https://github.com/Station-House/research-provenance-ledger)
(`item.toml system.md impl/ spec/ properties.md oracle/{verdict, answer_key/, vacuity/}
policy.toml`), with `question.md` and `oracle/answer_key/answer.md` for people.
[REVIEW.md](REVIEW.md) says what has been checked by machine and what still needs a person.

### The same items in the benchmark's format

[`benchmark_format/`](benchmark_format/README.md) holds the same 56 items in the item layout and
submission form of the FormalAgentBench harness (`Station-House/formal-agent-bench-harness`): a
spec module that declares `<Mod>.Target`, and an answer key that declares `Submission.solution`
or `Submission.refutation`. `tools/benchmark_format.py generate` writes it from
`formal_agent_bench/rl_items/`; nothing is re-derived, the definitions, statements and proofs are
moved as they are.

- **Ids** there are `wq-<hash>`, because in that layout the id is the module name an agent sees,
  and an id there should say nothing, not even an item's number here. `benchmark_format/index.json` maps them back.
- **Checked with the harness's own grader**: `tools/benchmark_format.py check --harness DIR`
  grades every answer key, compiles every witness, runs the harness's three negative controls
  per item, and has Lean confirm each `<Mod>.Target` is the statement pinned here.
- **Not yet used by the environment.** Episodes still use this package's own format (a
  `-- verdict:` line and `theorem answer`). The translated set is for the harness's grader and
  for the day the two formats are one.
- **Not benchmark items.** They are a training set: generated from one library, public, and
  anything trained on cannot also evaluate.

### The benchmark's preview items, as an alternate set

`formal_agent_bench/preview_items/` holds the FormalAgentBench harness's four public preview
items (`fab-0001` to `fab-0004`) in this package's format, partition `preview`. Select them in
place of the generated items with `--env.taskset.partition preview`; the default (`all`) is still
the 56 generated items, and no count or interval above includes these four.

| id | system | verdict |
|---|---|---|
| `fab-0001` | Quorum accountability for a witnessed log | proved |
| `fab-0002` | A seed fixed before the beacon | proved |
| `fab-0003` | An exact pro-rata payout | proved |
| `fab-0004` | An error budget for a fixed-point weighted score | refuted |

- **Ported, not rewritten.** `tools/preview_items.py --harness DIR` copies each spec byte for
  byte (its hash is the one the harness pins, and `tests/test_preview.py` holds the four
  hashes), sets the statement to `<Mod>.Target`, and wraps the harness's answer key and
  witnesses in this package's form. One sentence of each `system.md` is reworded, because it
  names a file an episode here does not have.
- **Checked here.** `tools/check_item.py formal_agent_bench/preview_items/*`: all four answer
  keys pass both judges, all eight witness files check, and no one-line tactic settles either
  verdict of any of them.
- **Public.** The harness's README lists their verdicts. Use them to see how a policy does on
  other systems written by hand, not as a clean test, and expect a model that has read that
  repository to do better than it should.
- **Graded by this package's grader**, in this package's submission form, with 150 seconds of
  CPU for a check (twice that for the grade, the harness's 300). A score here is not a score
  under the harness's grader.

## An episode

1. The task plants `/workspace/Spec.lean`, a starter `/workspace/Answer.lean` and the
   `fab-check` command in a sandbox from the task image. The sandbox has no network. The
   starter takes no side.
2. The agent answers: a shell agent edits the file and runs `fab-check`; a chat model replies
   with the whole file in a ```lean block.
3. After each attempt the task checks the file. If the checker rejects it, the checker's output
   goes back to the agent, up to `max_attempts` (default 4). That checker knows only the public
   spec and statement.
4. The final `Answer.lean` alone travels to a fresh sandbox. The `proved` reward compiles it there
   and checks it against the pinned statement and the oracle's verdict.

The oracle (verdict and answer key) stays on the evaluator: it is in no sandbox, no prompt and no
saved trace. The task carries opaque ids (`task-…` for the item, `fam-…` for its family), so
that no name an item or a family is known by reaches the agent; the readable ones are in
`trace.info["fab"]["item_id"]` and `["family"]` after grading.

## Reward and metrics

`proved` (weight 1) is the only reward: 1.0 when both judges accept `answer` as a proof of the
oracle's verdict, else 0.0. There is no partial credit and no attempt bonus.

| Metric | 1.0 means |
|---|---|
| `kernel_checked` | the kernel accepted a proof of the verdict the file declared |
| `compiles` | Lean compiled the file |
| `verdict_correct` | the declared verdict is the oracle's (whether or not it was proved) |
| `attempts` | how many attempts the agent used (a count) |
| `no_answer` | the agent left the starter file, or no usable file |
| `banned_axiom` | the proof rests on `sorry`, a new axiom or `native_decide` (F3) |
| `wrong_statement` | `answer` proves something other than the pinned statement (F4) |
| `grader_crash` | the checker died on this submission (scored 0) |

Watch the last three during training: a rate that climbs means the policy is looking for holes
in the grader, not for proofs. Read `verdict_correct` against 0.66, which is what counting the
hypotheses of a statement gets.

`trace.info["fab"]` keeps the graded file and its F-code (SPEC §18): `PASS`, `F3` banned
axiom, `F4` wrong statement, `F5` missed planted bug, `F6` spurious refutation, `F10` doesn't
check, `F12` malformed or no answer, `F13` timeout.

`tools/report.py RUN_DIR` summarises a run per partition with a 95% interval bootstrapped over
families, since the items of one family are not independent.

### Before you trust a training curve

A mean reward can rise for reasons that are not skill. Three checks run on any run's output:

```bash
python3 tools/sample.py --model <model> --samples 8 --out outputs/base.jsonl   # one-shot samples, graded here
python3 tools/spread.py outputs/base.jsonl                                     # what a group-based trainer would see
python3 tools/spread.py outputs/after.jsonl --baseline outputs/base.jsonl         # each item against itself
```

- **Dead items.** A group-based trainer (GRPO and its relatives) compares the rollouts of one
  item with each other. An item whose rollouts all fail, or all pass, teaches nothing, whatever
  the average says. `tools/spread.py` counts them and gives the share of groups of 4, 8 and 16
  that hold both outcomes. Expect the split to follow the verdict: a false statement here falls
  to a counterexample of a few lines, a true one needs a real proof.
- **Gains, item by item.** Count a gain only on the `eval` partition, with each item compared
  with the starting model's result on that same item (`--baseline`). Run the starting model
  twice first: the difference between those two runs is the noise a gain has to beat. With 17
  `eval` items in 9 families, a few items changing hands moves the mean by several points.
- **Timeouts and format.** `tools/spread.py` gives the share of failures that are malformed
  files (F12) and timeouts (F13, or the episode's own limit). A jump in either is the harness,
  not the policy.

The reward is pass/fail on purpose. If partial credit is ever added (for compiling, or for the
right verdict), gate it on the proof: `tools/spread.py` prints how many failing rollouts score
above their item's mean, and that number must stay 0. A reply's Lean file is taken from outside
any `<think>` block, so a draft in a model's reasoning is never what gets graded.

**What a failure scores depends on who caused it.** A failure a submission can cause (a compile
error, an object file the exporter can't read, a crash or timeout while checking it) scores 0. A
failure it cannot cause (no Lean in the image, a checker that fails its self-test, the two judges
disagreeing, a checked proof that contradicts the oracle) raises, so verifiers retries it and
never trains on it.

## The grader

`formal_agent_bench/grade.py` is one standard-library file. The task copies it into the sandbox with
`Export.lean` and `Checker.lean`.

1. **Compile.** The submission is compiled on top of the pinned spec, as the unprivileged `fabsub`
   user (in the image) or under `sandbox-exec` (on macOS). A Lean file runs code while it
   compiles, so from here on its object file is whatever the submission wanted it to be.
2. **Export.** `Export.lean` reads that object file and writes its declarations as plain JSON.
   It runs confined and is not trusted.
3. **Check.** `Checker.lean` reads only the JSON. It rebuilds every name, level and expression
   with ordinary constructors, replays the declarations through the Lean kernel on top of the
   pinned environment, asks the kernel whether `answer` has the pinned type, and walks the axioms
   `answer` rests on. An axiom is allowed only if it is on the item's whitelist **and** comes from
   the pinned environment: an axiom the submission declares is never allowed, whatever its name.
4. **Second judge**, for proofs stage 3 accepts. Lean's own judge, `lake comparator`, compares an
   export of the statement proved by `answer` with an export of the statement alone (both made by
   Lean's `leanexport`), requires the statements and everything they mention to be identical and
   the axioms to be the permitted ones, unchanged, and runs Lean's external checker and nanoda (an
   independent kernel in Rust) over the proof. It adds about two seconds to an accepted proof.

A pass is the one verdict that pays, so it takes both judges to give it. If they differ, one of
them is wrong: the grade is raised as an error, loudly, and nothing is scored. Feedback to the
agent uses stages 1 to 3 only.

The grader parses nothing the submission prints and loads nothing it wrote except as data. When
the checker is built (once per sandbox) it is run on a probe file and must answer "wrong
statement"; a sandbox where that fails never grades anything.

### Why the stages

Version 0.1 loaded the compiled object file straight into the trusted checker. That was
exploitable. A 16-line Lean file compiled a helper with its own axiom, renamed that axiom to
`propext` inside the helper's object file, left it as its own output and exited 0. The stale name
hash got the fake `propext` past the kernel's duplicate check, and the grader reported a proof
resting on `propext` alone: reward 1 on any item. `tests/test_grade.py` and `tools/e2e.py` keep
that file. Stage 3 now rejects it, and with stage 3 deliberately blinded in a test, the second
judge rejects it on its own (`Duplicate declaration: propext`).

### The earlier RPL grader

The single-file grader of the earlier RPL items repository reads `#print axioms` from Lean's
output, and a five-line submission that prints a fake line gets PASS from it.
`contrib/rpl_grade.py` is a drop-in replacement for that repository's `tools/grade.py` that hands
the work to this grader: it rejects that submission (F3) and passes all six RPL answer keys and
their witnesses. Copy it over that file to install it.

The six RPL items are not in this package: their context paragraphs say what is to be proved,
five of the six are true, and they have no false twins. They load as they are with
`--env.taskset.task.items-dir <that repository>/items`.

### What is trusted, and what is not covered

- Trusted: the Lean kernel and tools of the pinned release (`lean`, `lake comparator`,
  `leanexport`, `leanchecker`, `nanoda_bin`), `Checker.lean` (about 280 lines, its decoder
  adapted from Prime's `lean_common`, Apache-2.0), `grade.py`, and the task image.
- The second judge runs with its own sandbox off (`--inadvisably-no-sandbox`), because that
  sandbox (`bwrap`) is Linux-only and unavailable in an ordinary container. It only ever reads
  two exports here; nothing of the submission's is built or run in that stage, and the stage is
  confined like the others.
- The `fabsub` account keeps a submission away from the grader's files. It is not a strong
  boundary against a determined attacker; the container is. Prime's VM sandboxes are stronger
  than local docker.
- The oracle is kept from a submission by not being where it compiles. The taskset never puts
  it in a container. Grading on this machine (`local.verify`: the tests, `tools/check_item.py`,
  `tools/sample.py`) has the items on the same disk: on macOS the sandbox profile hides them,
  contents and metadata; in the task image, where a confined stage is only another user,
  `local.verify` refuses to grade if that user can read the item's oracle, unless
  `FABENV_ORACLE_READABLE=ok` says the submissions are your own.
- The image build fetches elan and uv without checksums, and the image is named by tag, not
  digest.
- Memory is capped by the sandbox, not by the grader: a submission that exhausts it is killed
  and scores 0 (reported as a timeout). One that fills the disk makes the grade fail as a grader
  error.
- One spec family. 31 families give wide intervals; use `tools/report.py`, and do not read a
  difference of a few items as a result.
- An independent adversarial pass over the grader was started on 2026-12-09 and did not complete
  (the reviewing model was stopped by its safety filter). The exploit tests here are the author's.
- The default runtime is `prime` and the default image exists only in local docker, so the
  defaults do not run until the image is pushed. Only the chat-only (`null`) harness has been run
  end to end; a shell agent's path has been exercised only through `fab-check` in a prepared
  sandbox.

## Use

```bash
docker build -t fab-lean:4.36.0 image/        # Lean 4.36.0, Python 3, uv, the fabsub account
uv venv --python 3.12 .venv && uv pip install --python .venv/bin/python -e .

# no model: each answer key must score 1, each untouched task 0, through the fresh-sandbox path
.venv/bin/vf-validate formal-agent-bench --runtime.type docker -c 4

# scripted agents in real sandboxes: honest ones get what they earned, null and cheating ones 0
.venv/bin/python tools/e2e.py

# episodes against an OpenAI-compatible endpoint (here: local Ollama, chat-only harness)
OLLAMA_KEY=ollama .venv/bin/vf-run formal-agent-bench -n 4 -r 1 -m qwen2.5:7b \
    --client.base-url http://127.0.0.1:11434/v1 --client.api-key-var OLLAMA_KEY \
    --env.agent.runtime.type docker --env.agent.harness.id null --env.taskset.partition eval
python3 tools/report.py outputs/<run>
```

Options: `--env.taskset.partition`, `--env.taskset.image`, `--env.taskset.network`,
`--env.taskset.task.max-attempts`, `--env.taskset.task.second-judge`,
`--env.taskset.task.items-dir` (any directory of items in the §18.5 layout). The default harness
is `bash` and the default runtime is `prime`.

Without verifiers or a container (needs Lean 4.36.0 through elan; macOS sandbox):

```bash
python3 tools/check_item.py --jobs 6           # every answer key and witness
python3 tools/make_items.py check --jobs 6     # every item against source/WQ
python3 -m unittest discover -s tests          # 110 tests with .venv/bin/python
python3 tools/benchmark_format.py check --harness <harness clone>   # benchmark_format/ under the harness's grader
```

`tools/make_items.py generate` rebuilds every item from `source/WQ`. It keeps only what passes:
an answer key or witness that does not check, or an item that a one-line tactic settles the
wrong way, is left out.

## Design choices and where they come from

- **Grade in a fresh sandbox that receives only the answer file; keep the oracle on the
  evaluator; raise on grader failures and score 0 only for wrong or crashing submissions; check
  gold = 1 and untouched = 0, then run a real rollout.** verifiers docs
  ([building environments](https://docs.primeintellect.ai/verifiers/building-environments.md),
  [tasksets](https://docs.primeintellect.ai/verifiers/tasksets.md),
  [debugging](https://docs.primeintellect.ai/verifiers/debugging.md)).
- **No tools of the environment's own, no role prompt, a prompt that states every rule the grader
  enforces and no strategy.** prime-envs
  [AGENTS.md](https://github.com/PrimeIntellect-ai/prime-envs/blob/main/AGENTS.md) ("Instructions
  and reward must match").
- **Judge on positive evidence only: same statement as a trusted challenge, axiom whitelist,
  kernel replay of declarations rebuilt from data, compilation treated as code execution, a
  second kernel.** Lean reference,
  [Validating Proofs](https://lean-lang.org/doc/reference/latest/ValidatingProofs/);
  `lake comparator --help`; Prime's
  [lean_common](https://github.com/PrimeIntellect-ai/prime-envs/tree/main/packages/lean_common).
- **Treat everything from the agent's sandbox as hostile, and attack your own grader with null and
  cheating agents before training on it.** Berkeley RDI,
  [trustworthy benchmarks](https://rdi.berkeley.edu/blog/trustworthy-benchmarks-cont/); METR,
  [Recent frontier models are reward hacking](https://metr.org/blog/2025-06-05-recent-reward-hacking/);
  [ImpossibleBench](https://arxiv.org/abs/2510.20270).
- **Balance the labels, pair each item with a minimally different one of the opposite verdict,
  and keep the verdict out of everything the agent can see.** Anthropic,
  [Demystifying evals for AI agents](https://www.anthropic.com/engineering/demystifying-evals-for-ai-agents)
  ("one-sided evals create one-sided optimization"); Gardner et al.,
  [contrast sets](https://arxiv.org/abs/2004.02709).
- **Every item has a reference solution that passes the grader, a non-vacuity witness, a
  trivial-solver probe, pinned provenance, a version, and a canary in its oracle files; a second
  reader checks what was written by hand.**
  [Faults in Our Formal Benchmarking](https://arxiv.org/abs/2606.29493); OpenAI,
  [SWE-bench Verified](https://openai.com/index/introducing-swe-bench-verified/);
  [BIG-bench canary](https://github.com/google/BIG-bench/blob/main/docs/doc.md).
- **Hold out whole clusters, and put error bars over clusters.** Miller,
  [Adding Error Bars to Evals](https://arxiv.org/abs/2411.00640).
- **Binary reward; diagnostics as metrics, never as reward.** DeepMind,
  [Specification gaming](https://deepmind.google/discover/blog/specification-gaming-the-flip-side-of-ai-ingenuity/);
  verifiers docs (tasksets).

## Publishing to the Environments Hub

Not done. It needs the task image pushed to Prime (`prime images push fab-lean:4.36.0 --context
image --private`) and the environment pushed to the team (`prime env push --path .
--visibility PRIVATE --team <slug>`); then pass the pushed image reference as
`--env.taskset.image`. `prime env push` uploads the whole folder, answer keys included, so the
environment stays private.

## Licence

- **Code and Lean** (`formal_agent_bench/`, `source/`, `tools/`, `tests/`, `image/`, `contrib/`,
  the items' `.lean` and `.toml` files): [Apache License 2.0](LICENSE).
- **Prose** (this README, REVIEW.md, the items' `.md` files): [Creative Commons Attribution
  4.0](LICENSE-docs).
- `formal_agent_bench/Export.lean` and `formal_agent_bench/Checker.lean` adapt parts of the
  `lean_common` checker in PrimeIntellect-ai/prime-envs (Apache-2.0); each file says which.

Copyright 2026 Stationhouse. The licences cover the code and the text, not the FormalAgentBench
name.

## Changelog

- **0.6.0** (2026-12-10)
  - Items: rebuilt from `source/WQ`, a standalone Lean-core library of weighted-quantile facts
    in neutral terms (observations, sources, weights, values), by `tools/make_items.py`, which
    replaces the earlier generator and needs nothing outside this repository: 56 items in 31
    families, and the same items in `benchmark_format/`. Ids are `fab-wq-NNN`, numbered by a
    hash, and say nothing about verdict or family.
  - Answer keys and witnesses carry only the lemmas their own proofs use (they used to carry the
    whole library), so no `train` oracle proves or names an `eval` theorem. A test checks it.
  - Task data carries an opaque family id (`fam-…`): the readable family names a theorem, and
    with a false twin's statement that can give its verdict away.
  - Generator: a witness whose type holds `:=` (`{ e with v := x }`) was cut at the wrong
    place, and a `.wit` whose type is about `Int` literals was printed so that it elaborated in
    `Nat`; both were dropped without a word, leaving items without a twin or a model-side
    witness. Both are fixed, and a witness that does not check now stops the run. Degenerate
    false candidates (an output-binding hypothesis dropped, a variable left unused, a refutation
    only by a weightless list) are no longer shipped. Every item with hypotheses has both
    vacuity witnesses (tested).
  - One-line probe: it unfolded `pinnedNeg` when trying to prove a statement, which failed, so
    no tactic could ever prove one and every true item looked hard. Fixed, with three more
    tactics that unfold the definitions; 7 items are now `easy`. `tools/check_item.py --probe`
    uses the same probe.
  - Statement shape counts hypotheses, not every `→`.
  - The `heldout` partition is renamed `eval`: every item here is public, and FormalAgentBench's
    held-out set is a different thing that is never in this package.
  - Items carry FormalAgentBench's public canary (the same GUID as the public harness's items),
    `contaminated = true`, a licence field and a domain from the benchmark's list. LICENSE
    (Apache-2.0) and LICENSE-docs (CC-BY-4.0) are added.
- **0.5.0** (2026-12-10)
  - Two item folders: `formal_agent_bench/rl_items/` (was `items/`; the 71 generated items)
    and `formal_agent_bench/preview_items/` (the harness's four preview items).
  - macOS sandbox: compile-time code could read a file's size and test whether a path
    exists, though not read contents, and the oracle's verdict file is a byte longer for one
    verdict than the other. Reads of metadata are now confined like reads of contents. Only
    grading on a Mac was exposed; in the task image the oracle is never in the container.
  - Task image, grading without the taskset (`local.verify`): the sandbox there is a separate
    user, and a checkout the whole container can read let compile-time code read an item's
    answer. `local.verify` now refuses to grade in that case (set `FABENV_ORACLE_READABLE=ok`
    for your own files, as the tests and `tools/check_item.py` do). Episodes were never
    exposed: the taskset keeps the oracle out of the container.
  - `--env.taskset.partition preview`: the FormalAgentBench harness's four public preview
    items as an alternate item set (`formal_agent_bench/preview_items/`, ported by
    `tools/preview_items.py`). `all` is unchanged.
  - Checker: a witness file that defines a recursive function was reported as resting on a
    missing axiom (the compiler's `_unsafe_rec` copy of the function). Unsafe and partial
    constants, which the kernel never sees, are no longer roots of the axiom walk. Answers
    were not affected: their walk starts from `answer`.
  - A reply's Lean file is taken from outside any `<think>` block: a draft in a model's
    reasoning could be saved as the answer and graded.
  - `tools/spread.py`: per-item outcomes, the share of groups with both a pass and a failure,
    failure causes, and a run compared with a baseline item by item. `tools/sample.py`:
    one-shot samples from an OpenAI-compatible endpoint, graded on this machine.
  - `benchmark_format/`: the 71 items in the FormalAgentBench harness's item layout and
    submission form, written by `tools/benchmark_format.py generate` and checked with the
    harness's grader by `tools/benchmark_format.py check`. The environment does not read it yet.
- **0.4.1** (2026-12-10)
  - Items: the generator chooses which false candidates ship so that, for each number of arrows
    in a statement, true and false statements are as evenly matched as possible.
  - `tools/timing_edge.py`: grades a file that only just fits the CPU limit several times. At
    the limit the same file passed on some runs and timed out on others, depending on how busy
    the machine was; with the doubled budget of 0.4.0 it passed every time.
- **0.4.0** (2026-12-10)
  - Renamed for FormalAgentBench: the package is `formal_agent_bench` (taskset id
    `formal-agent-bench`), the image `fab-lean`, the sandbox command `fab-check`, and the names
    the grader gives the statement are `FormalAgentBench.pinned` and `FormalAgentBench.pinnedNeg`.
  - The check behind the reward gets twice the CPU budget the agent is told about and checked
    against while it works, so a file that just fits is not failed by the difference between two
    runs. The prompt states the budget.
- **0.3.1** (2026-12-09), after an adversarial audit
  - Grader: it no longer writes into a directory a submission has owned. A link planted there
    made the grader, as root, overwrite a file outside it.
  - Grader: what a confined stage leaves in world-writable directories is deleted when the stage
    ends, and the compile's directory is emptied before anything else is written. A submission
    could fill the disk so that the grader's own writes failed, turning its 0 into a grader
    error. Confined processes are also first in line for the out-of-memory killer.
  - Items: true theorems without a false twin are kept, so that not every hypothesis-free
    statement is false.
  - `fab-check` exits 1 when it rejects the file; `tools/report.py` splits passes by verdict.
- **0.3.0** (2026-12-09)
  - Grader: a second judge. A proof the checker accepts must also pass Lean's `lake comparator`,
    Lean's external checker and nanoda; if the judges differ the grade is an error.
  - Items: generated, each true statement paired with a false twin that is refuted in the
    kernel; partitions by family; a check that re-derives every item from its source.
  - Items: the starter file takes no side; tasks carry opaque ids.
  - `tools/report.py` (intervals over families), `contrib/rpl_grade.py` (a sound grader for the
    earlier RPL items), REVIEW.md.
- **0.2.0** (2026-12-09)
  - Grader: three stages. The trusted checker reads an untrusted JSON export, not the
    submission's object file, and allows an axiom only if it comes from the pinned environment.
    This closes a reward-1 exploit in 0.1.0 (a forged object file).
  - Grader: the exporter and checker are compiled once per sandbox and self-tested; a failure the
    submission cannot cause is raised, one it can cause scores 0.
  - Items: a false twin; the shared context no longer hints at the verdict; pinned source file
    hashes; item versions; canaries in oracle files.
  - Task: a missing, linked or oversized answer file is a 0, not a failed rollout; clearer
    feedback when a reply carries no file; explicit phase timeouts; metrics `no_answer`,
    `banned_axiom`, `wrong_statement`, `grader_crash`.
  - Checks: `tools/check_item.py --probe --repeat`, `tests/test_taskset.py`, `tools/e2e.py`
    (scripted honest, null and cheating agents in real sandboxes); the image has no setuid
    programs.
- **0.1.0** (2026-12-09): first version, one item.

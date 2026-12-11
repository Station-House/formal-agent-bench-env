"""What an episode says to the agent. Nothing here may depend on the oracle."""
import re

from .grade import parse_submission

ANSWER_PATH = "/workspace/Answer.lean"
SPEC_PATH = "/workspace/Spec.lean"
_LEAN_BLOCK = re.compile(r"```lean4?[ \t]*\n(.*?)```", re.S)
# A reasoning model served without a reasoning parser puts its thinking in the reply. A draft in
# there is not the answer, even when nothing follows it (thinking cut off by the token limit).
_REASONING = re.compile(r"<(think|thinking)>.*?(?:</\1>|\Z)", re.S)


def statement_block(item):
    opens = f"open {' '.join(item.opens)} in\n" if item.opens else ""
    return f"{opens}{item.statement}"


def question(item):
    """The question as a person reads it: context, pinned spec, statement."""
    # less the title line, and the comment line some items put above it
    context = re.sub(r"\A(?:<!--.*?-->\s*)?#[^\n]*\n+", "", item.system, flags=re.S).strip()
    return f"""## Context
{context}

## Specification (pinned, Lean {item.checker.split()[-1]}, core library only, no Mathlib)
```lean
{item.spec_source().rstrip()}
```

## Statement
Decide whether this holds, and prove your verdict in Lean 4:
```lean
{statement_block(item)}
```"""


def task_prompt(item, max_attempts):
    """The opening message of an episode. It states every rule the grader enforces and no
    other, and it never says which verdict is right."""
    opened = f" with `open {' '.join(item.opens)}` in effect" if item.opens else ""
    axioms = ", ".join(f"`{a}`" for a in sorted(item.axiom_whitelist))
    return f"""{question(item)}

## What to submit
A complete Lean file:
- Its first line is `-- verdict: proved` or `-- verdict: refuted`.
- It defines `theorem answer` whose type is the statement (proved) or its negation (refuted).
  The grader names the statement `FormalAgentBench.pinned` and its negation `FormalAgentBench.pinnedNeg`, so
  `theorem answer : FormalAgentBench.pinned := ...` is accepted too.
- It is compiled right after the specification{opened}. Add any helper lemmas and definitions
  you need; `import` lines are not allowed.
- The Lean kernel re-checks every declaration, and `answer` may rest only on the axioms
  {axioms}. So `sorry`, new axioms and `native_decide` fail.
- Lean has {item.cpu_seconds} seconds of CPU time to compile it.

Write the file to `{ANSWER_PATH}`, or reply with the whole file in one ```lean block (the last
such block of your reply is saved there). The specification is at `{SPEC_PATH}`. If you have a
shell, `fab-check` compiles and kernel-checks `{ANSWER_PATH}` the way the grader will.

You have {max_attempts} attempt{'s' if max_attempts != 1 else ''}. After a failed attempt the checker's output comes back to you."""


def starter(item):
    """The file an episode starts from. It takes no side (a starter that said `proved` would
    nudge every episode that way) and so it is not a submission: it grades as malformed, 0."""
    return """-- Replace this file with your answer.
-- Its first line must be `-- verdict: proved` or `-- verdict: refuted`. Then define
--   theorem answer : FormalAgentBench.pinned       (to prove the statement), or
--   theorem answer : FormalAgentBench.pinnedNeg    (to refute it).
"""


def _left(left):
    return f"You have {left} attempt{'s' if left != 1 else ''} left."


def retry_prompt(feedback, left):
    return f"""The checker did not accept that file:

{feedback}

{_left(left)} Send the corrected, complete file."""


def no_answer_prompt(left):
    return f"""There is no answer yet: `{ANSWER_PATH}` is unchanged, and your reply has no ```lean block to save there.

{_left(left)} Write the file, or reply with the complete file in one ```lean block."""


def extract_lean(reply):
    """The Lean file a reply carries, or None: its last ```lean block that opens with a verdict
    line, else its last ```lean block (which the checker will then reject for its first line,
    and say so). Blocks inside `<think>` reasoning don't count."""
    blocks = _LEAN_BLOCK.findall(_REASONING.sub("", reply or ""))
    for block in reversed(blocks):
        if parse_submission(block)[0] is not None:
            return block
    return blocks[-1] if blocks else None

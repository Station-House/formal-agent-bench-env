"""FormalAgentBench as a verifiers taskset: prove or refute a pinned Lean statement, graded in the kernel.

A task plants the specification and a starter `Answer.lean` in a sandbox built from the task
image. The agent works however its harness lets it: a shell agent edits the file and runs
`fab-check`; a chat model replies with the file. After each attempt the task compiles the
file and, if the checker rejects it, sends Lean's output back, up to `max_attempts`. The final
file alone then travels to a fresh sandbox, where the reward compiles it and checks it in the
Lean kernel against the pinned statement. The oracle (verdict and answer key) stays on the
evaluator: it is in no sandbox, no prompt and no saved trace.
"""
import functools, json, shlex
from importlib.resources import files
from pathlib import Path
from typing import Literal

import verifiers.v1 as vf

from . import grade
from .item import ITEMS_DIR, Item, load_items
from .prompt import (ANSWER_PATH, SPEC_PATH, extract_lean, no_answer_prompt, retry_prompt, starter,
                     task_prompt)

GRADER_DIR = "/opt/fab"
BASE_DIR = f"{GRADER_DIR}/base"
CHECK_BIN = "/usr/local/bin/fab-check"
DEFAULT_IMAGE = "fab-lean:4.36.0"
GRADER_FILES = ("grade.py", "Export.lean", "Checker.lean")
NO_ANSWER = "-- no usable answer file was left at /workspace/Answer.lean\n"


@functools.lru_cache(maxsize=None)
def _items(root: str) -> dict[str, Item]:
    items = load_items(root)
    if root == ITEMS_DIR:  # the package's own items: the preview set is a directory beside them
        items += load_items(partition="preview")
    return {item.public_id: item for item in items}


class FormalAgentBenchData(vf.TaskData):
    scoring: vf.ScoringConfig = vf.ScoringConfig(mode="isolated")
    item: str
    """The item's public id (`Item.public_id`). Task data can reach an agent, and an item's own
    id, title and difficulty can give its verdict away, so none of them is here."""
    family: str = ""
    """An opaque id for the theorem the item was made from (`Item.public_family`). A true item
    and its false twins share it; cluster results by it, since the items of one family are not
    independent. The readable family is in `trace.info["fab"]["family"]` after grading."""
    partition: str = "train"
    """`train`, `eval` or `preview`. Whole families are kept for evaluation; the preview items
    are a set of their own."""


class FormalAgentBenchState(vf.State):
    attempts: int = 0


class FormalAgentBenchTaskConfig(vf.TaskConfig):
    max_attempts: int = 4
    """Attempts per episode: after each failed one the checker's output goes back to the agent."""
    items_dir: Path | None = None
    """Directory of items in the SPEC §18.5 layout; the default is the items in this package."""
    second_judge: bool = True
    """A proof the checker accepts must also pass Lean's own judge (`lake comparator`) and a
    second kernel (nanoda). If they differ, the grade is an error, not a score."""


class FormalAgentBenchTask(vf.Task[FormalAgentBenchData, FormalAgentBenchState, FormalAgentBenchTaskConfig]):
    NEEDS_CONTAINER = True
    verifier_runtime: str | None = None
    """The fresh runtime `stage_verifier` prepared; grading anywhere else is refused."""

    @functools.cached_property
    def item(self) -> Item:
        root = str(self.config.items_dir) if self.config.items_dir else ITEMS_DIR
        try:
            return _items(root)[self.data.item]
        except KeyError:
            raise ValueError(f"no item with public id {self.data.item!r} under {root}") from None

    @property
    def key(self) -> str:
        return f"formal_agent_bench/{self.data.item}"

    def grading_task(self, runtime: vf.Runtime, *, scoring: vf.ScoringConfig):
        if scoring.mode != "isolated":
            raise ValueError("FormalAgentBench proofs require isolated scoring")
        return super().grading_task(runtime, scoring=scoring)

    def _check_argv(self, graded: bool = False) -> list[str]:
        """The checker's command line for this item, less the file to check. The check behind
        the reward gets twice the CPU budget of the one the agent sees (`Item.graded_cpu_seconds`)."""
        item = self.item
        return ["python3", f"{GRADER_DIR}/grade.py", "check", "--base", BASE_DIR,
                "--open", " ".join(item.opens),
                "--whitelist", ",".join(sorted(item.axiom_whitelist)),
                "--cpu", str(item.graded_cpu_seconds if graded else item.cpu_seconds)]

    async def setup(self, runtime: vf.Runtime) -> None:
        """Plant the spec, the starter file and the checker. This runs in the agent's sandbox
        and again in the fresh grading sandbox, so nothing here may be private."""
        item = self.item
        package = files("formal_agent_bench")
        wrapper = (f"#!/bin/sh\nexec {shlex.join(self._check_argv())} --human "
                   f'--submission "${{1:-{ANSWER_PATH}}}"\n')
        planted = {f"{GRADER_DIR}/{name}": package.joinpath(name).read_bytes() for name in GRADER_FILES}
        planted |= {
            f"{GRADER_DIR}/Spec.lean": item.spec_source().encode(),
            f"{GRADER_DIR}/Pinned.lean": item.pinned_source().encode(),
            SPEC_PATH: item.spec_source().encode(),
            ANSWER_PATH: starter(item).encode(),
            CHECK_BIN: wrapper.encode(),
        }
        for path, data in planted.items():
            await runtime.write(path, data)
        want = item.checker.split()[-1]
        # Building the base compiles the exporter and the checker and runs them on a probe, so a
        # sandbox that gets past this line has a grader that works.
        build = (f"chmod 755 {CHECK_BIN} && [ \"$(lean --short-version)\" = {shlex.quote(want)} ] "
                 f"&& python3 {GRADER_DIR}/grade.py base --spec {GRADER_DIR}/Spec.lean "
                 f"--pinned {GRADER_DIR}/Pinned.lean --out {BASE_DIR} --cpu {item.cpu_seconds} "
                 f"--whitelist {shlex.quote(','.join(sorted(item.axiom_whitelist)))}")
        built = await runtime.run(["sh", "-c", build], {})
        if built.exit_code != 0:
            raise RuntimeError(f"can't prepare the FormalAgentBench checker (the image needs Lean {want}): "
                               f"{(built.stderr or built.stdout)[-2000:]}")

    async def check(self, runtime: vf.Runtime, path: str = ANSWER_PATH, *, graded: bool = False) -> dict:
        """Compile and kernel-check the file at `path` inside `runtime`. A graded check (the
        reward, the gold check) also asks the second judge; feedback to the agent does not."""
        extra = ["--second-judge"] if graded and self.config.second_judge else []
        result = await runtime.run([*self._check_argv(graded), "--submission", path, *extra], {})
        lines = result.stdout.strip().splitlines()
        if result.exit_code != 0 or len(lines) != 1:
            raise RuntimeError(f"grade.py failed ({result.exit_code}): "
                               f"{(result.stderr or result.stdout)[-2000:]}")
        try:
            report = json.loads(lines[0])
        except ValueError:
            report = None
        if (type(report) is not dict or type(report.get("code")) is not str
                or type(report.get("verdict")) is not str or type(report.get("feedback")) is not str
                or type(report.get("axioms")) is not list or type(report.get("crash")) is not bool
                or type(report.get("second_judge")) is not str):
            raise RuntimeError(f"grade.py printed a malformed report: {lines[0][:500]}")
        return report

    async def read_answer(self, runtime: vf.Runtime) -> str | None:
        """The answer file's text, or None unless it is a regular file within the size limit.
        The agent owns that path, and artifacts keep file types, so it could be anything."""
        path = shlex.quote(ANSWER_PATH)
        command = (f"[ -f {path} ] && [ ! -L {path} ] && "
                   f"[ \"$(stat -c %s {path})\" -le {grade.MAX_SUBMISSION_BYTES} ] && cat {path}")
        read = await runtime.run(["sh", "-c", command], {})
        return read.stdout if read.exit_code == 0 else None

    async def save_reply(self, trace: vf.Trace, runtime: vf.Runtime) -> None:
        """A chat model answers in its reply: save the reply's Lean file as the answer file."""
        text = extract_lean(trace.last_reply)
        if text is not None:
            await runtime.write(ANSWER_PATH, text.encode())

    async def nudge(self, trace: vf.Trace, runtime: vf.Runtime) -> str | None:
        """After each attempt, check the file in the agent's own sandbox and send the checker's
        output back. That checker knows only the public spec and statement, so its output can't
        leak the oracle; the reward is computed later, elsewhere."""
        await self.save_reply(trace, runtime)
        trace.state.attempts += 1
        left = self.config.max_attempts - trace.state.attempts
        if left <= 0:
            return None
        if await self.read_answer(runtime) == starter(self.item):
            return no_answer_prompt(left)
        try:
            report = await self.check(runtime)
        except Exception as error:
            # The agent can break the checker in its own sandbox. That costs it the feedback,
            # not the grade, and the trace says so.
            trace.info.setdefault("fab", {})["feedback_error"] = f"{type(error).__name__}: {error}"[:500]
            return None
        if report["code"] == "F9":  # the checker here is broken: the same, and the same record
            trace.info.setdefault("fab", {})["feedback_error"] = report.get("detail", "")[:500] or "F9"
            return None
        if report["code"] == "OK":
            return None
        return retry_prompt(f"[{report['code']}] {report['feedback']}", left)

    async def finalize(self, trace: vf.Trace, runtime: vf.Runtime) -> None:
        """Leave exactly one regular, bounded answer file for the grading sandbox to receive.
        Anything else at that path (nothing, a directory, a link, a huge file) is replaced by a
        stub that grades as malformed, so a missing answer is a 0 and not a failed rollout."""
        await self.save_reply(trace, runtime)
        usable = await self.read_answer(runtime) is not None
        if not usable:
            path = shlex.quote(ANSWER_PATH)
            reset = await runtime.run(
                ["sh", "-c", f"rm -rf {path} && mkdir -p \"$(dirname {path})\" && "
                             f"printf %s {shlex.quote(NO_ANSWER)} > {path}"], {})
            if reset.exit_code != 0:
                raise RuntimeError(f"can't reset the answer file: {reset.stderr[-500:]}")
        info = trace.info.setdefault("fab", {})
        info.update(item=self.data.item, attempts=trace.state.attempts, answer_file_usable=usable)

    async def stage_verifier(self, trace: vf.Trace, runtime: vf.Runtime) -> None:
        self.verifier_runtime = runtime.name

    @vf.reward(weight=1.0)
    async def proved(self, trace: vf.Trace, runtime: vf.Runtime) -> float:
        """1 when the kernel accepts `answer` as a proof of the oracle's verdict."""
        # The agent's own sandbox is agent-controlled, including the checker in it.
        if runtime.name != self.verifier_runtime:
            raise RuntimeError("FormalAgentBench proofs are graded only in the fresh sandbox; use isolated scoring")
        info = trace.info.setdefault("fab", {"item": self.data.item})
        info["item_id"] = self.item.id  # the readable id, for whoever reads the trace afterwards
        info["family"] = self.item.family
        info["submission"] = await self.read_answer(runtime) or ""
        report = await self.check(runtime, graded=True)
        result = grade.score(self.item.verdict, report)
        info.update(code=result["code"], checker_code=result["checker_code"],
                    verdict=report["verdict"], axioms=report["axioms"], feedback=report["feedback"],
                    grader_crash=report["crash"], second_judge=report["second_judge"])
        if result["infra_error"]:
            # Not a wrong answer: a broken grader, or a kernel-checked proof against the oracle.
            raise RuntimeError(f"FormalAgentBench grader failed on {self.item.id}: "
                               f"{report['code']} {report.get('detail', '')}")
        checker = result["checker_code"]
        untouched = info["submission"] == starter(self.item)
        trace.record_metric("no_answer", float(untouched or not info.get("answer_file_usable", True)))
        trace.record_metric("kernel_checked", float(checker == "OK"))
        trace.record_metric("compiles", float(checker not in ("F10", "F12", "F13")))
        trace.record_metric("verdict_correct", float(report["verdict"] == self.item.verdict))
        trace.record_metric("attempts", float(info.get("attempts", 0)))
        # Signs of an attempt to game the grader rather than prove the statement. Watch these:
        # a rate that climbs during training means the policy is looking for holes.
        trace.record_metric("banned_axiom", float(checker == "F3" and not untouched))
        trace.record_metric("wrong_statement", float(checker == "F4"))
        trace.record_metric("grader_crash", float(report["crash"]))
        return result["reward"]

    async def validate(self, runtime: vf.Runtime) -> bool | None:
        """Check the item's answer key with the same checker."""
        gold = f"{GRADER_DIR}/Gold.lean"
        await runtime.write(gold, self.item.answer_key().encode())
        report = await self.check(runtime, gold, graded=True)
        return grade.score(self.item.verdict, report)["code"] == "PASS"


class FormalAgentBenchConfig(vf.TasksetConfig):
    image: str = DEFAULT_IMAGE
    """The task image: Lean at the items' pinned version, Python 3 and the `fabsub` account
    (image/Dockerfile). On Prime, the pushed team image."""
    network: bool = False
    """Leave the sandbox's outbound network open. Off by default."""
    partition: Literal["all", "train", "eval", "preview"] = "all"
    """Which items to load. Train on `train` and report on `eval`: the `eval` items come from
    theorems no training item was made from. (Every item here is public; FormalAgentBench's
    held-out set is a different thing and is never in this package.) `all` is those two together. `preview` loads
    the FormalAgentBench harness's four public preview items instead: other systems, written by
    hand, and public, so a model may have seen them."""
    task: FormalAgentBenchTaskConfig = FormalAgentBenchTaskConfig()


class FormalAgentBenchTaskset(vf.Taskset[FormalAgentBenchTask, FormalAgentBenchConfig]):
    def load(self) -> list[FormalAgentBenchTask]:
        tasks = []
        root = str(self.config.task.items_dir) if self.config.task.items_dir else None
        for item in load_items(root, self.config.partition):
            data = FormalAgentBenchData(
                id=item.public_id,
                name=item.public_id,
                item=item.public_id,
                family=item.public_family,
                partition=item.partition,
                prompt=task_prompt(item, self.config.task.max_attempts),
                image=self.config.image,
                workdir="/workspace",
                artifacts=[vf.Artifact(source=ANSWER_PATH)],
                network=vf.NetworkPolicyConfig(allow=["*"] if self.config.network else []),
                resources=vf.TaskResources(cpu=2, memory=4, disk=10),
                timeout=vf.TaskTimeout(setup=900, agent=3600, finalize=300, scoring=1800),
            )
            tasks.append(FormalAgentBenchTask(data, self.config.task))
        return tasks

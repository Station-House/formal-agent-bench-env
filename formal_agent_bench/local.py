"""Grade on this machine, without verifiers or a container: `verify(item, text)`.

The taskset runs the same grader (grade.py) inside the task image; this entry point is for the
tests, for checking an item's oracle, and for quick looks at a submission.
"""
import functools, hashlib, os, pwd, subprocess, sys
from dataclasses import dataclass, field

from . import grade
from .item import Item


@dataclass(frozen=True)
class Result:
    code: str                  # PASS, or an F-code (SPEC §18): F3 F4 F5 F6 F9 F10 F12 F13
    reward: float              # 1.0 only for PASS
    feedback: str              # safe to show the policy: says nothing about the oracle
    checker_code: str = ""     # what the proof check alone said, before the oracle verdict
    verdict: str = ""          # the verdict the submission declared
    axioms: tuple = ()
    infra_error: bool = False  # the reward is not evidence about the policy: drop the sample
    detail: str = field(default="", repr=False)

    @property
    def passed(self):
        return self.code == "PASS"


def base_dir(item):
    """The item's compiled spec, pinned statement, exporter and checker, built once per (Lean
    version, spec, statement, checker sources) under the user's cache directory."""
    lean, _, ver = grade.toolchain()
    want = item.checker.split()[-1]
    if ver != want:
        raise grade.HarnessError(f"item {item.id} pins Lean {want}, but {lean} is {ver}")
    spec, pinned = item.spec_source(), item.pinned_source()
    tools = [source for _, source, _ in grade.tool_sources()]
    whitelist = sorted(item.axiom_whitelist)
    key = hashlib.sha256("\0".join((ver, spec, pinned, *tools, *whitelist)).encode()).hexdigest()[:32]
    root = os.environ.get("FABENV_CACHE") or os.path.join(
        os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "fab-env")
    dest = os.path.join(root, key)
    if not os.path.isfile(os.path.join(dest, "Pinned.olean")):
        # every base on this machine holds the same compiled exporter and checker: build them
        # with the first base and copy them into the rest
        marker = os.path.join(root, "tools-" + hashlib.sha256("\0".join((ver, *tools)).encode()).hexdigest()[:32])
        donor = None
        if os.path.exists(marker):
            with open(marker, encoding="utf-8") as f:
                donor = f.read().strip()
            if not os.path.isfile(os.path.join(donor, "Pinned.olean")):
                donor = None
        grade.build_base(spec, pinned, dest, item.cpu_seconds, whitelist, tools_from=donor)
        if donor is None:
            with open(marker, "w", encoding="utf-8") as f:
                f.write(dest)
    return dest


@functools.lru_cache(maxsize=None)
def _oracle_exposed(path):
    """Whether a submission's compile-time code could read this item's oracle. On macOS the
    sandbox profile hides it. In the task image a confined stage is only another user, and reads
    whatever that user may: an item directory the whole container can read is an open book.
    (The taskset never has this problem: it keeps the oracle out of the container.)"""
    if grade.sandbox_mode() != "setuid":
        return False
    user = pwd.getpwnam(grade.SUB_USER)
    probe = subprocess.run([sys.executable, "-c", "import sys; open(sys.argv[1]).read(1)",
                            os.path.join(path, "oracle", "verdict")],
                           user=user.pw_uid, group=user.pw_gid, extra_groups=[],
                           stdin=subprocess.DEVNULL, capture_output=True)
    return probe.returncode == 0


def verify(item, text, second_judge=True):
    """Grade `text` (a Lean file as a string) against `item`, as the reward does: a proof the
    checker accepts must also pass Lean's own judge. Never raises on a bad submission."""
    if not isinstance(item, Item):
        raise TypeError("verify() needs an Item")
    if os.environ.get("FABENV_ORACLE_READABLE") != "ok" and _oracle_exposed(item.path):
        return Result("F9", 0.0, "The grader failed; this attempt was not graded.", "F9", infra_error=True,
                      detail=f"the sandbox user `{grade.SUB_USER}` can read {item.path}/oracle, so a submission "
                             "could read the answer while it compiles. Grade through the taskset, or keep "
                             "the items where only root can read them. For files you wrote yourself (answer "
                             "keys, tests) set FABENV_ORACLE_READABLE=ok.")
    try:
        base = base_dir(item)
    except Exception as e:
        return Result("F9", 0.0, "The grader failed; this attempt was not graded.", "F9",
                      infra_error=True, detail=f"{type(e).__name__}: {e}")
    rep = grade.check(base, text, item.opens, item.axiom_whitelist, item.graded_cpu_seconds, second_judge)
    s = grade.score(item.verdict, rep)
    feedback = rep["feedback"]
    if s["infra_error"]:
        feedback = "The grader failed; this attempt was not graded."
    elif s["code"] == "PASS":
        feedback = "Accepted: the kernel checked the proof."
    detail = rep["detail"]
    if rep["code"] == "OK" and s["code"] == "F9":
        detail = f"ORACLE CONFLICT: checked proof of `{rep['verdict']}`, oracle says `{item.verdict}`"
    return Result(s["code"], s["reward"], feedback, s["checker_code"], rep["verdict"],
                  tuple(rep["axioms"]), s["infra_error"], detail)

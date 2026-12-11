#!/usr/bin/env python3
"""FormalAgentBench Lean grader: check one submission against one pinned statement.

One file, standard library only, so the taskset can copy it into a sandbox (with Export.lean and
Checker.lean beside it) and run it there.

  grade.py base  --spec Spec.lean --pinned Pinned.lean --out DIR [--cpu N]
  grade.py check --base DIR --submission FILE [--open "A B"] [--whitelist a,b] [--cpu N]

`check` prints one JSON line: {"code", "feedback", "verdict", "axioms", "crash", "detail"}.
`code` is OK when the kernel accepted `answer` as a proof of the verdict the file declares, else
an F-code (SPEC §18): F3 banned axiom, F4 wrong statement, F10 doesn't check, F12 malformed,
F13 timeout, F9 the grader itself failed. It never sees the oracle; `score` adds that on the
caller's side.

Three stages, each confined:

1. Compile the submission (untrusted text) on top of the pinned spec. A submission runs code
   while it compiles, so from here on its object file is whatever the submission wanted it to be.
2. Export (Export.lean): read that object file and write its declarations out as plain JSON.
3. Check (Checker.lean): rebuild the declarations from the JSON with ordinary constructors,
   replay them through the Lean kernel on top of the pinned environment, ask the kernel whether
   `answer` has the pinned type, and walk the axioms it rests on.

Nothing the submission prints is parsed, and nothing it wrote is loaded by trusted code except
as data, so it can neither talk nor forge its way to a pass.

Who is to blame for a failure decides what it scores. A failure that the submission can cause
(a compile error, a file the exporter can't read, a crash or a timeout while checking it) is the
submission's: reward 0. A failure it cannot cause (no Lean, no sandbox, a spec that doesn't
build, a checker that fails its self-test) is the grader's: code F9, which callers must not
score.
"""
import argparse, json, os, pwd, re, resource, shutil, signal, stat, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SUB_USER = "fabsub"
STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
MAX_SUBMISSION_BYTES = 200_000
MAX_OUTPUT_BYTES = 200_000
MAX_OLEAN_BYTES = 256 * 1024 * 1024
MAX_EXPORT_BYTES = 64 * 1024 * 1024
MAX_FILE_BYTES = 512 * 1024 * 1024
FEEDBACK_CHARS = 4000
PROBE = "theorem answer : True := trivial\n"
TOOLS = (("FabExport", "Export.lean", "unsafe def main (args : List String) : IO UInt32 := "
          "FormalAgentBench.Export.main args"),
         ("FabChecker", "Checker.lean", "def main (args : List String) : IO UInt32 := "
          "FormalAgentBench.main args"))
# What `lake comparator` asks an export to contain besides the theorem and the permitted axioms:
# the constants the kernel treats specially (Lake.CLI.Check.primitiveTargets in Lean 4.36), and
# the quotient primitives when `Quot.sound` is permitted.
PRIMITIVES = ("Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
              "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
              "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat",
              "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam")
QUOT = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")
JUDGED = "FormalAgentBench.check"
MAX_JUDGE_EXPORT_BYTES = 512 * 1024 * 1024
_VERDICT = re.compile(r"\A\s*--[ \t]*verdict:[ \t]*(proved|refuted)[ \t]*$", re.M)
_NOT_GRADED = "The grader failed; this attempt was not graded."


def judge_targets(whitelist):
    """The declarations to export for the second judge, as `lake comparator` would pick them."""
    quot = QUOT if "Quot.sound" in whitelist else ()
    return [*quot, JUDGED, *sorted(whitelist), *PRIMITIVES]


class HarnessError(Exception):
    """The grader itself is broken (no Lean, no sandbox, a spec that doesn't build)."""


# ---------------------------------------------------------------- toolchain

_TOOLCHAIN = None


def toolchain():
    """(lean binary, sysroot, version), resolved once past any elan shim, so the binary that
    runs confined is a fixed file."""
    global _TOOLCHAIN
    if _TOOLCHAIN is None:
        lean = os.environ.get("LEAN") or shutil.which("lean") or os.path.expanduser("~/.elan/bin/lean")
        try:
            # cwd may hold a lean-toolchain file, which makes an elan shim pick the pinned release
            root = subprocess.run([lean, "--print-prefix"], capture_output=True, text=True,
                                  timeout=300, cwd=os.path.dirname(HERE), check=True).stdout.strip()
            real = os.path.realpath(os.path.join(root, "bin", "lean"))
            ver = subprocess.run([real, "--short-version"], capture_output=True, text=True,
                                 timeout=300, check=True).stdout.strip()
        except (OSError, subprocess.SubprocessError) as e:
            raise HarnessError(f"can't run Lean ({lean}): {e}") from None
        _TOOLCHAIN = (real, os.path.realpath(root), ver)
    return _TOOLCHAIN


def tool_sources():
    """The Lean sources of the exporter and the checker, which travel with this file."""
    out = []
    for module, filename, stub in TOOLS:
        try:
            with open(os.path.join(HERE, filename), encoding="utf-8") as f:
                out.append((module, f.read(), stub))
        except OSError as e:
            raise HarnessError(f"can't read {filename} next to grade.py: {e}") from None
    return out


# ---------------------------------------------------------------- confinement

def sandbox_mode():
    """How untrusted processes are confined here.

    sandbox-exec  macOS: no network, no child processes, reads (of contents and of metadata)
                  only from the system, the toolchain and the named directories, writes only
                  to the work directory.
    setuid        Linux as root with a `fabsub` account (the task image): the process runs as that
                  unprivileged user, which owns only its work directory, and every process of
                  that user is killed when the stage ends. The network is the container's to
                  cut off (the task's network policy does).
    none          no confinement; only when FABENV_SANDBOX=none says so.
    """
    mode = os.environ.get("FABENV_SANDBOX", "auto")
    if mode == "none":
        return "none"
    if mode != "auto":
        raise HarnessError(f"FABENV_SANDBOX must be `auto` or `none`, got {mode!r}")
    if sys.platform == "darwin" and os.path.exists("/usr/bin/sandbox-exec"):
        return "sandbox-exec"
    if sys.platform.startswith("linux") and os.geteuid() == 0:
        try:
            pwd.getpwnam(SUB_USER)
            return "setuid"
        except KeyError:
            pass
    raise HarnessError("no sandbox here. Submissions run code at compile time: grade in the task "
                       "image (as root, with its `fabsub` account), on macOS, or set "
                       "FABENV_SANDBOX=none inside a throwaway container.")


def _sb(path):
    return '"' + os.path.realpath(path).replace("\\", "\\\\").replace('"', '\\"') + '"'


def _seatbelt(read, write, spawn=False):
    """A sandbox-exec profile: no network, no writes but to `write`, and no reads, of contents
    or of metadata, but from the system, `read` and `write`. Metadata counts: a file's size or
    its mere presence can say what its contents would (an oracle's verdict file is a byte longer
    for one verdict than for the other)."""
    rules = ["(version 1)", "(allow default)", "(deny network*)",
             "(deny file-write*)", '(deny file-read* (subpath "/"))',
             '(allow file-read* (literal "/"))']
    if not spawn:
        rules.insert(3, "(deny process-fork)")
    for p in ("/usr", "/bin", "/sbin", "/System", "/Library", "/dev", "/private/var/db", "/private/etc"):
        rules.append(f'(allow file-read* (subpath "{p}"))')
    rules += [f"(allow file-read* (subpath {_sb(p)}))" for p in list(read) + list(write)]
    # Reaching an allowed directory takes the metadata, and only that, of each directory above
    # it, and of the links macOS keeps at the root.
    above = set()
    for p in list(read) + list(write):
        p = os.path.realpath(p)
        while p != "/":
            p = os.path.dirname(p)
            above.add(p)
    rules += [f"(allow file-read-metadata (literal {_sb(p)}))" for p in sorted(above - {"/"})]
    rules.append('(allow file-read-metadata (literal "/tmp") (literal "/var") (literal "/etc"))')
    rules += [f"(allow file-write* (subpath {_sb(p)}))" for p in write]
    rules.append('(allow file-write-data (literal "/dev/null"))')
    return ["/usr/bin/sandbox-exec", "-p", "\n".join(rules)]


def _kill_user(uid):
    """Kill every process of `uid`: nothing a submission started may outlive its stage."""
    for _ in range(5):
        found = False
        for pid in os.listdir("/proc"):
            if not pid.isdigit():
                continue
            try:
                if os.stat(f"/proc/{pid}").st_uid == uid:
                    os.kill(int(pid), signal.SIGKILL)
                    found = True
            except OSError:
                pass
        if not found:
            return


WORLD_WRITABLE = ("/tmp", "/var/tmp", "/dev/shm", "/run/lock")


def _reclaim(uid, keep=()):
    """Delete everything `uid` owns in the directories anyone may write to, except under `keep`.
    A confined stage can leave files there. Left alone they could fill the disk, and then it
    would be the grader's own writes that fail: a submission could turn its 0 into a grader
    error. Called when the stage's processes are all dead, so nothing races it."""
    keep = tuple(os.path.realpath(k) for k in keep)
    for top in WORLD_WRITABLE:
        for root, dirs, names in os.walk(top, topdown=False):
            for name in names + dirs:
                path = os.path.join(root, name)
                try:
                    info = os.lstat(path)
                    if info.st_uid != uid or any(path == k or path.startswith(k + os.sep) for k in keep):
                        continue
                    os.rmdir(path) if stat.S_ISDIR(info.st_mode) else os.unlink(path)
                except OSError:
                    pass


def _prune(directory, keep_name):
    """Empty `directory` of everything but the regular file `keep_name` (if it is one)."""
    for name in os.listdir(directory):
        path = os.path.join(directory, name)
        info = os.lstat(path)
        if stat.S_ISDIR(info.st_mode):
            shutil.rmtree(path, ignore_errors=True)
        elif name != keep_name or not stat.S_ISREG(info.st_mode):
            os.unlink(path)


def _run(argv, cwd, read, write, cpu_seconds, lean_path, stdout_path=None, spawn=False):
    """Run argv confined. Returns (returncode | None on timeout, captured output). Output is
    stdout and stderr together, or stderr alone when stdout goes to `stdout_path`. `spawn` lets
    the process start others (the official judge runs its kernels as child processes); only a
    stage that executes nothing of the submission's gets it."""
    mode = sandbox_mode()
    kwargs, prefix, uid = {}, [], None
    if mode == "sandbox-exec":
        prefix = _seatbelt(read, write, spawn)
    elif mode == "setuid":
        user = pwd.getpwnam(SUB_USER)
        uid = user.pw_uid
        kwargs = {"user": uid, "group": user.pw_gid, "extra_groups": []}
        for p in write:
            os.chown(p, uid, user.pw_gid)

    def limits():
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds + 5))
        resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_FILE_BYTES, MAX_FILE_BYTES))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        if mode == "setuid":
            resource.setrlimit(resource.RLIMIT_NPROC, (256, 256))
            try:  # if memory runs out, this process goes first, not the grader
                with open("/proc/self/oom_score_adj", "w") as f:
                    f.write("1000")
            except OSError:
                pass

    # A panic in the exporter or the checker must end the stage, not carry on with a default.
    # LEAN_SYSROOT saves the Lean tools from running `lean` to find their own installation.
    env = {"PATH": "/usr/bin:/bin", "HOME": cwd, "TMPDIR": cwd, "LEAN_PATH": lean_path,
           "LANG": "C.UTF-8", "LEAN_ABORT_ON_PANIC": "1", "LEAN_SYSROOT": toolchain()[1]}
    with tempfile.TemporaryFile() as log:
        stdout = open(stdout_path, "wb") if stdout_path else log
        try:
            proc = subprocess.Popen(prefix + argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                    stdout=stdout, stderr=log if stdout_path else subprocess.STDOUT,
                                    preexec_fn=limits, start_new_session=True, **kwargs)
        finally:
            if stdout_path:
                stdout.close()
        try:
            # CPU time is the limit that counts; the wall clock is only a backstop, set wide
            # so that a busy host doesn't turn a slow check into a failed one.
            code = proc.wait(timeout=3 * cpu_seconds + 30)
        except subprocess.TimeoutExpired:
            code = None
        finally:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            proc.wait()
            if uid is not None:
                _kill_user(uid)
                _reclaim(uid, keep=write)
        log.seek(0)
        out = log.read(MAX_OUTPUT_BYTES).decode("utf-8", "replace")
    if code is not None and code in (-signal.SIGXCPU, -signal.SIGKILL):
        code = None  # the CPU limit fired
    return code, out


# ---------------------------------------------------------------- pinned base

def _tool(name):
    """A program of the pinned Lean release (`lake`, `leanexport`, `nanoda_bin`)."""
    path = os.path.join(toolchain()[1], "bin", name)
    if not os.path.isfile(path):
        raise HarnessError(f"this Lean release has no `{name}`; the second judge needs Lean 4.35 or later")
    return path


def build_base(spec, pinned, dest, cpu_seconds=120, whitelist=STANDARD_AXIOMS, tools_from=None):
    """Build everything a check needs into `dest`: the compiled spec and pinned statement, the
    compiled exporter and checker under tools/, and the second judge's challenge under judge/.
    All of it is compiled under the same confinement as a submission and then checked end to end
    on a probe, so a base that exists is a base that works. `dest` must not exist; it appears
    only when complete. `tools_from` is another base built from the same exporter and checker
    sources, whose compiled tools are copied in place of compiling them again."""
    lean, sysroot, _ = toolchain()
    tools = tool_sources()
    whitelist = tuple(sorted(whitelist))
    if tools_from:
        for module, source, _ in tools:
            with open(os.path.join(tools_from, "tools", module + ".lean"), encoding="utf-8") as f:
                if f.read() != source:
                    raise HarnessError(f"{tools_from} was built from other checker sources")
    parent = os.path.dirname(os.path.abspath(dest))
    os.makedirs(parent, exist_ok=True)
    build = tempfile.mkdtemp(prefix="build-", dir=parent)
    try:
        os.chmod(build, 0o755)
        tools_dir = os.path.join(build, "tools")
        os.mkdir(tools_dir, 0o755)
        units = [(build, "Spec", spec, build), (build, "Pinned", pinned, build)]
        if tools_from:
            for name in os.listdir(os.path.join(tools_from, "tools")):
                shutil.copy(os.path.join(tools_from, "tools", name), os.path.join(tools_dir, name))
        else:
            units += [(tools_dir, module, source, tools_dir) for module, source, _ in tools]
        for where, name, src, lean_path in units:
            with open(os.path.join(where, name + ".lean"), "w", encoding="utf-8") as f:
                f.write(src)
            code, out = _run([lean, "-o", name + ".olean", name + ".lean"], where,
                             read=[sysroot, build], write=[where], cpu_seconds=max(cpu_seconds, 300),
                             lean_path=lean_path)
            if code != 0 or not os.path.isfile(os.path.join(where, name + ".olean")):
                raise HarnessError(f"{name}.lean doesn't compile in {where} (the directory must "
                                   f"be reachable by the user that compiles):\n{out[-3000:]}")
        for module, _, stub in tools:
            with open(os.path.join(tools_dir, f"Run{module}.lean"), "w", encoding="utf-8") as f:
                f.write(f"import {module}\n{stub}\n")
        # The second judge's side of the comparison: for each verdict, the statement as a
        # theorem with no proof, exported by Lean's own exporter, and the judge's configuration.
        judge_dir = os.path.join(build, "judge")
        os.mkdir(judge_dir, 0o755)
        for target in ("pinned", "pinnedNeg"):
            module = f"FabChallenge_{target}"
            with open(os.path.join(judge_dir, module + ".lean"), "w", encoding="utf-8") as f:
                f.write(f"import Pinned\ntheorem {JUDGED} : FormalAgentBench.{target} := sorry\n")
            code, out = _run([lean, "-o", module + ".olean", module + ".lean"], judge_dir,
                             read=[sysroot, build], write=[judge_dir], cpu_seconds=max(cpu_seconds, 300),
                             lean_path=build)
            export = os.path.join(judge_dir, target + ".ndjson")
            if code == 0:
                code, out = _run([_tool("leanexport"), module, "--", *judge_targets(whitelist)], judge_dir,
                                 read=[sysroot, build], write=[], cpu_seconds=max(cpu_seconds, 300),
                                 lean_path=f"{build}:{judge_dir}", stdout_path=export)
            if code != 0 or not os.path.isfile(export) or not os.path.getsize(export):
                raise HarnessError(f"can't prepare the second judge's challenge ({target}):\n{out[-3000:]}")
            with open(os.path.join(judge_dir, target + ".json"), "w", encoding="utf-8") as f:
                json.dump({"challenge_module": module, "solution_module": "FabStated",
                           "theorem_names": [JUDGED], "permitted_axioms": list(whitelist),
                           "external_kernels": {"nanoda": [_tool("nanoda_bin")]}}, f)
        _tool("lake")
        if sandbox_mode() == "setuid":  # hand the finished base back to root, read-only to fabsub
            for root, dirs, names in os.walk(build):
                for name in [root] + [os.path.join(root, n) for n in names]:
                    os.chown(name, 0, 0)
        # Self-test: a file that proves `True` must come back as "wrong statement". Anything
        # else means the exporter or the checker doesn't work here, and every later failure
        # would be blamed on a submission.
        probe = _check(build, PROBE, "FormalAgentBench.pinned", (), STANDARD_AXIOMS, max(cpu_seconds, 300))
        if probe["code"] != "F4":
            raise HarnessError(f"the checker failed its self-test: {probe}")
        try:
            os.rename(build, dest)
        except OSError:
            if not os.path.isfile(os.path.join(dest, "Pinned.olean")):
                raise
    finally:
        shutil.rmtree(build, ignore_errors=True)
    return dest


# ---------------------------------------------------------------- grading

def parse_submission(text):
    """(verdict, None) or (None, why it's malformed)."""
    if type(text) is not str:
        return None, f"a submission must be text, got {type(text).__name__}"
    try:
        raw = text.encode("utf-8")
    except UnicodeEncodeError:
        return None, "the submission is not valid UTF-8"
    if len(raw) > MAX_SUBMISSION_BYTES:
        return None, f"the submission is over {MAX_SUBMISSION_BYTES} bytes"
    if "\0" in text:
        return None, "the submission contains a NUL byte"
    m = _VERDICT.match(text)
    if not m:
        return None, "the first line must be `-- verdict: proved` or `-- verdict: refuted`"
    return m.group(1), None


def read_submission(path):
    """The submission file as text, or (None, why). It may come from an agent's sandbox, so it is
    opened without following links and must be a regular file of bounded size."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as e:
        return None, f"can't open the submission file ({e.strerror})"
    with os.fdopen(fd, "rb") as f:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            return None, "the submission is not a regular file"
        raw = f.read(MAX_SUBMISSION_BYTES + 1)
    if len(raw) > MAX_SUBMISSION_BYTES:
        return None, f"the submission is over {MAX_SUBMISSION_BYTES} bytes"
    try:
        return raw.decode("utf-8"), None
    except UnicodeDecodeError:
        return None, "the submission is not valid UTF-8"


def _clean(out, header_lines):
    """Lean's messages, with line numbers as the submission's author counts them."""
    return re.sub(r"\bSubmission\.lean:(\d+):",
                  lambda m: f"line {max(1, int(m.group(1)) - header_lines)}:", out).strip()


def _report(code, feedback="", verdict="", axioms=(), detail="", crash=False, second_judge="not run"):
    return {"code": code, "feedback": feedback[:FEEDBACK_CHARS], "verdict": verdict or "",
            "axioms": list(axioms), "crash": crash, "second_judge": second_judge,
            "detail": detail[:FEEDBACK_CHARS]}


def _take(path, dest, limit):
    """Copy a file a confined stage wrote to `dest`, out of that stage's reach. False unless it
    is a regular file (no links) of at most `limit` bytes."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError:
        return False
    with os.fdopen(fd, "rb") as src:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_size > limit:
            return False
        with open(dest, "wb") as dst:
            shutil.copyfileobj(src, dst)
    os.chmod(dest, 0o644)
    return True


def _second_judge(base, safe, target, cpu_seconds):
    """Ask Lean's own judge (`lake comparator`) about a proof the checker accepted. Returns None
    when it agrees, else what it said.

    The judge compares two exports made by Lean's exporter: the challenge, built with the base
    (the statement as a theorem with no proof), and the solution, built here (the same theorem
    proved by the submission's `answer`). It requires the two statements, and everything they
    mention, to be identical; the proof to rest only on the permitted axioms, unchanged; and the
    export to pass Lean's external checker and nanoda, an independent kernel written in Rust.
    """
    lean, sysroot, _ = toolchain()
    kind = target.rsplit(".", 1)[-1]
    judge_dir = os.path.join(base, "judge")
    with open(os.path.join(judge_dir, kind + ".json"), encoding="utf-8") as f:
        whitelist = json.load(f)["permitted_axioms"]
    # Untrusted: state the theorem over the submission and export it. This loads the
    # submission's object file (our copy of it, in `safe`), so its output is, once more, only
    # data. The file is written into a directory of its own, made here and empty until now: we
    # never write into a directory a confined stage has owned, where a link could be waiting.
    stating = tempfile.mkdtemp(prefix="fab-state-")
    scratch = tempfile.mkdtemp(prefix="fab-judge-")
    try:
        os.chmod(stating, 0o700)
        os.chmod(scratch, 0o700)
        with open(os.path.join(stating, "FabStated.lean"), "w", encoding="utf-8") as f:
            f.write(f"import Submission\ntheorem _root_.{JUDGED} : _root_.{target} := _root_.answer\n")
        path = f"{base}:{safe}:{stating}"
        code, out = _run([lean, "-o", "FabStated.olean", "FabStated.lean"], stating,
                         read=[sysroot, base, safe], write=[stating], cpu_seconds=cpu_seconds,
                         lean_path=path)
        if code != 0:
            return "the theorem could not be stated over the submission: " + out[-1500:]
        export = os.path.join(safe, "FabStated.ndjson")
        code, out = _run([_tool("leanexport"), "FabStated", "--", *judge_targets(whitelist)], stating,
                         read=[sysroot, base, safe, stating], write=[], cpu_seconds=cpu_seconds,
                         lean_path=path, stdout_path=export)
        if code != 0 or os.path.getsize(export) > MAX_JUDGE_EXPORT_BYTES:
            return "the theorem could not be exported: " + out[-1500:]
        # Trusted: the judge reads the two exports and runs the kernels. Nothing of the
        # submission's executes here, which is why the judge's own sandbox (bwrap, Linux only)
        # is not needed.
        code, out = _run([_tool("lake"), "comparator", "--config", os.path.join(judge_dir, kind + ".json"),
                          "--challenge-from-export", os.path.join(judge_dir, kind + ".ndjson"),
                          "--solution-from-export", export, "--inadvisably-no-sandbox"], scratch,
                         read=[sysroot, base, safe], write=[scratch], cpu_seconds=cpu_seconds,
                         lean_path=base, spawn=True)
    finally:
        shutil.rmtree(stating, ignore_errors=True)
        shutil.rmtree(scratch, ignore_errors=True)
    return None if code == 0 else f"`lake comparator` exited with {code}: " + out[-1500:]


def _check(base, text, target, opens, whitelist, cpu_seconds, second_judge=False):
    lean, sysroot, _ = toolchain()
    base = os.path.realpath(base)  # the stages run in other directories
    tools = os.path.join(base, "tools")
    if not os.path.isfile(os.path.join(base, "Pinned.olean")) or not os.path.isdir(tools):
        raise HarnessError(f"no pinned base at {base}")
    header = "import Pinned\n" + (f"open {' '.join(opens)}\n" if opens else "")
    work = tempfile.mkdtemp(prefix="fab-work-")   # the submission's own directory
    safe = tempfile.mkdtemp(prefix="fab-safe-")   # ours: nothing confined writes here
    try:
        os.chmod(work, 0o700)
        os.chmod(safe, 0o755)

        # 1. Compile. Only Lean's messages are used from this stage, and only as feedback.
        with open(os.path.join(work, "Submission.lean"), "w", encoding="utf-8") as f:
            f.write(header + text + "\n")
        code, out = _run([lean, "-o", "Submission.olean", "Submission.lean"], work,
                         read=[sysroot, base], write=[work], cpu_seconds=cpu_seconds,
                         lean_path=base)
        # Whatever else the compile left in its directory goes now, before we write anything:
        # the object file is the only thing we want from it, and the disk it filled is ours.
        _prune(work, "Submission.olean")
        if code is None:
            return _report("F13", f"Lean ran past the {cpu_seconds}s limit.")
        if code != 0:
            return _report("F10", "Lean rejected the file:\n" + _clean(out, header.count("\n")))
        olean = os.path.join(safe, "Submission.olean")
        taken = _take(os.path.join(work, "Submission.olean"), olean, MAX_OLEAN_BYTES)
        shutil.rmtree(work, ignore_errors=True)  # the submission's directory is not used again
        if not taken:
            return _report("F10", "Lean produced no object file:\n" + _clean(out, header.count("\n")))

        # 2. Export. The object file is hostile, so this stage may crash or lie; its output is
        # only ever read as data.
        export = os.path.join(safe, "Submission.json")
        code, out = _run([lean, "--run", os.path.join(tools, "RunFabExport.lean"), olean], safe,
                         read=[sysroot, base, safe], write=[], cpu_seconds=cpu_seconds,
                         lean_path=tools, stdout_path=export)
        if code is None:
            return _report("F13", f"Reading the compiled submission ran past the {cpu_seconds}s limit.")
        if code != 0 or os.path.getsize(export) > MAX_EXPORT_BYTES:
            return _report("F12", "The compiled submission could not be read back "
                           "(it is malformed, or too large).", detail="exporter: " + out[-2000:])

        # 3. Check, from the JSON alone.
        code, out = _run([lean, "--run", os.path.join(tools, "RunFabChecker.lean"), sysroot, base,
                          export, target, ",".join(whitelist)], safe,
                         read=[sysroot, base, safe], write=[], cpu_seconds=cpu_seconds,
                         lean_path=tools)
        if code is None:
            return _report("F13", f"The kernel check ran past the {cpu_seconds}s limit.")
        try:
            lines = out.splitlines()
            rep = json.loads(lines[0]) if code == 0 and len(lines) == 1 else None
        except ValueError:
            rep = None
        if type(rep) is not dict or type(rep.get("ok")) is not bool:
            # The checker passed its self-test when this base was built, so a crash here is the
            # doing of this submission (a term too deep for the stack, say).
            return _report("F10", "The checker could not process the compiled submission.",
                           crash=True, detail="checker output: " + out[-2000:])
        axioms = rep.get("axioms")
        if type(axioms) is not list or any(type(a) is not str for a in axioms):
            return _report("F9", _NOT_GRADED, detail="checker report: " + out[-2000:])
        if not rep["ok"]:
            fcode, msg = rep.get("code"), rep.get("msg")
            if fcode not in ("F3", "F4", "F10", "F12") or type(msg) is not str:
                return _report("F9", _NOT_GRADED, detail="checker report: " + out[-2000:])
            return _report(fcode, msg, axioms=sorted(axioms))
        if set(axioms) - set(whitelist):  # the checker decides; this only cross-checks it
            return _report("F9", _NOT_GRADED, detail="checker passed non-whitelisted axioms: " + out[-2000:])
        accepted = _report("OK", "The kernel checked the proof.", axioms=sorted(axioms))
        if second_judge and target != "-":
            # A pass is the one verdict that pays, so it takes two judges to give it. If they
            # differ, one of them is wrong, and that is the grader's failure, not a score.
            why = _second_judge(base, safe, target, cpu_seconds)
            if why is not None:
                return _report("F9", _NOT_GRADED, axioms=sorted(axioms), second_judge="disagreed",
                               detail="JUDGES DISAGREE: the checker accepted this proof and "
                                      "Lean's judge did not: " + why)
            accepted["second_judge"] = "agreed"
        return accepted
    finally:
        shutil.rmtree(work, ignore_errors=True)
        shutil.rmtree(safe, ignore_errors=True)


def check(base, text, opens=(), whitelist=STANDARD_AXIOMS, cpu_seconds=120, second_judge=False):
    """Grade `text` (a Lean file as a string) against the pinned base. Never raises on a bad
    submission; a broken grader comes back as code F9. With `second_judge`, a proof the checker
    accepts must also pass Lean's own judge and a second kernel."""
    verdict, why = parse_submission(text)
    if verdict is None:
        return _report("F12", "Malformed submission: " + why)
    try:
        target = "FormalAgentBench.pinned" if verdict == "proved" else "FormalAgentBench.pinnedNeg"
        rep = _check(base, text, target, tuple(opens), tuple(whitelist), int(cpu_seconds),
                     second_judge)
    except Exception as e:  # the worker must survive anything a submission can cause
        rep = _report("F9", _NOT_GRADED, detail=f"{type(e).__name__}: {e}")
    rep["verdict"] = verdict
    return rep


def check_module(base, text, opens=(), whitelist=STANDARD_AXIOMS, cpu_seconds=120):
    """Check a file that states its own theorems (an item's vacuity witnesses): every constant
    replays through the kernel and rests only on whitelisted axioms."""
    try:
        return _check(base, text, "-", tuple(opens), tuple(whitelist), int(cpu_seconds))
    except Exception as e:
        return _report("F9", "The grader failed.", detail=f"{type(e).__name__}: {e}")


def score(oracle_verdict, rep):
    """Combine a `check` report with the item's oracle verdict.

    Returns {"code", "reward", "checker_code", "infra_error"}: PASS (reward 1.0) when the kernel
    accepted a proof of the oracle's verdict. A failed attempt that declared the wrong verdict is
    F5 (missed planted bug) or F6 (spurious refutation). `infra_error` marks a result that says
    nothing about the policy (a broken grader, or a checked proof against the oracle): don't
    train on it.
    """
    if oracle_verdict not in ("proved", "refuted"):
        raise ValueError(f"bad oracle verdict {oracle_verdict!r}")
    code, verdict = rep["code"], rep["verdict"]
    out = {"code": code, "reward": 0.0, "checker_code": code, "infra_error": code == "F9"}
    if code == "OK":
        if verdict == oracle_verdict:
            out.update(code="PASS", reward=1.0)
        else:  # a kernel-checked proof against the oracle: the item is wrong, or the kernel is
            out.update(code="F9", infra_error=True)
    elif verdict and verdict != oracle_verdict and code not in ("F9", "F12", "F13"):
        out["code"] = "F5" if oracle_verdict == "refuted" else "F6"
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("base")
    b.add_argument("--spec", required=True)
    b.add_argument("--pinned", required=True)
    b.add_argument("--out", required=True)
    b.add_argument("--cpu", type=int, default=120)
    b.add_argument("--whitelist", default=",".join(STANDARD_AXIOMS))
    c = sub.add_parser("check")
    c.add_argument("--base", required=True)
    c.add_argument("--submission", required=True)
    c.add_argument("--open", default="")
    c.add_argument("--whitelist", default=",".join(STANDARD_AXIOMS))
    c.add_argument("--cpu", type=int, default=120)
    c.add_argument("--human", action="store_true", help="print the feedback instead of JSON")
    c.add_argument("--second-judge", action="store_true",
                   help="an accepted proof must also pass `lake comparator` and nanoda")
    args = ap.parse_args(argv)
    whitelist = [a for a in args.whitelist.split(",") if a]
    try:
        if args.cmd == "base":
            with open(args.spec, encoding="utf-8") as f:
                spec = f.read()
            with open(args.pinned, encoding="utf-8") as f:
                pinned = f.read()
            if not os.path.isfile(os.path.join(args.out, "Pinned.olean")):
                build_base(spec, pinned, args.out, args.cpu, whitelist)
            return 0
        text, why = read_submission(args.submission)
        if text is None:
            rep = _report("F12", "Malformed submission: " + why)
        else:
            rep = check(args.base, text, args.open.split(), whitelist, args.cpu, args.second_judge)
    except HarnessError as e:
        print(f"grade.py: {e}", file=sys.stderr)
        return 2
    if args.human:  # for a person or an agent at a shell: say it, and fail like a compiler does
        print(f"[{rep['code']}] {rep['feedback']}")
        return 0 if rep["code"] == "OK" else 1
    print(json.dumps(rep))
    return 0


if __name__ == "__main__":
    sys.exit(main())

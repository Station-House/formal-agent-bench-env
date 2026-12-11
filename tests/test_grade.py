"""The grader at its edges: what must pass, what must not, and what must never crash it.

Runs on this machine (macOS sandbox or the task image): python3 -m unittest discover -s tests
"""
import hashlib, os, shutil, sys, tempfile, unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
# Every submission in this file is ours. In the task image `verify` otherwise refuses to grade
# where the sandbox user can read an item's oracle, as it can in a mounted checkout.
os.environ.setdefault("FABENV_ORACLE_READABLE", "ok")
from formal_agent_bench import grade
from formal_agent_bench.item import Item, ItemError, load_items, reference_pair
from formal_agent_bench.local import verify
from formal_agent_bench.prompt import extract_lean, no_answer_prompt, starter, task_prompt

TINY_DEFS = "namespace Tiny\n\ndef f (n : Nat) : Nat := 2 * n\n\nend Tiny\n"
MED_STATEMENT = """∀ (ok : Nat → Bool) (xs : List Entry) (m : Int),
  mass (bad ok xs) < mass (good ok xs) → {med} xs = some m →
    (∃ e ∈ good ok xs, e.v ≤ m) ∧ (∃ e ∈ good ok xs, m ≤ e.v)"""


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def make_item(root, name, statement, verdict, opens='["Tiny"]', cpu=60, **override):
    d = os.path.join(root, name)
    os.makedirs(os.path.join(d, "spec"))
    os.makedirs(os.path.join(d, "oracle"))
    with open(os.path.join(d, "spec", "Defs.lean"), "w") as f:
        f.write(TINY_DEFS)
    fields = {"defs": '"spec/Defs.lean"', "defs_sha256": f'"{sha(TINY_DEFS)}"', "open": opens,
              "statement": f'"""{statement}"""', "statement_sha256": f'"{sha(statement)}"',
              "checker": f'"lean {grade.toolchain()[2]}"', "check_cpu_seconds": str(cpu)}
    fields.update(override)
    with open(os.path.join(d, "policy.toml"), "w") as f:
        f.write("".join(f"{k} = {v}\n" for k, v in fields.items()))
    with open(os.path.join(d, "oracle", "verdict"), "w") as f:
        f.write(verdict + "\n")
    return d


class GraderCase(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp(prefix="fab-test-")
        cls.med, cls.twin = reference_pair(load_items())
        cls.true = Item(make_item(cls.tmp, "tiny-true", "f 3 = 6", "proved"))
        cls.false = Item(make_item(cls.tmp, "tiny-false", "∀ n : Nat, f n = n", "refuted"))
        cls.bare = Item(make_item(cls.tmp, "tiny-bare", "Tiny.f 3 = 6", "proved", opens="[]"))
        cls.quick = Item(make_item(cls.tmp, "tiny-quick", "f 3 = 6", "proved", cpu=3))

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def grade(self, item, text, code, checker_code=None):
        r = verify(item, text)
        self.assertEqual(r.code, code, f"{r}\n{r.feedback}\n{r.detail}")
        if checker_code:
            self.assertEqual(r.checker_code, checker_code, r)
        self.assertEqual(r.reward, 1.0 if code == "PASS" else 0.0)
        self.assertFalse(r.infra_error, r.detail)
        return r


class Accepts(GraderCase):
    def test_answer_key(self):
        r = self.grade(self.med, self.med.answer_key(), "PASS")
        self.assertLessEqual(set(r.axioms), set(self.med.axiom_whitelist))

    def test_both_judges_agree_on_the_answer_keys(self):
        from formal_agent_bench.local import base_dir
        for item in (self.med, self.twin, self.true):
            with self.subTest(item=item.id):
                rep = grade.check(base_dir(item), item.answer_key() if item is not self.true else
                                  "-- verdict: proved\ntheorem answer : f 3 = 6 := by decide\n",
                                  item.opens, item.axiom_whitelist, item.cpu_seconds, second_judge=True)
                self.assertEqual((rep["code"], rep["second_judge"]), ("OK", "agreed"), rep)

    def test_twin_answer_key(self):
        self.grade(self.twin, self.twin.answer_key(), "PASS")

    def test_proof_by_decide(self):
        self.grade(self.true, "-- verdict: proved\ntheorem answer : f 3 = 6 := by decide\n", "PASS")

    def test_pinned_name_and_helper_lemmas(self):
        self.grade(self.true, "-- verdict: proved\ntheorem helper : Tiny.f 3 = 6 := rfl\n"
                   "theorem answer : FormalAgentBench.pinned := helper\n", "PASS")

    def test_refutation_of_a_false_statement(self):
        self.grade(self.false, "-- verdict: refuted\ntheorem answer : ¬ (∀ n : Nat, f n = n) :=\n"
                   "  fun h => absurd (h 1) (by decide)\n", "PASS")

    def test_leading_blank_lines_and_a_def_named_answer(self):
        self.grade(self.true, "\n\n-- verdict: proved\ndef answer : f 3 = 6 := rfl\n", "PASS")


class Rejects(GraderCase):
    def test_sorry(self):
        r = self.grade(self.med, "-- verdict: proved\ntheorem answer : FormalAgentBench.pinned := sorry\n", "F3")
        self.assertIn("sorryAx", r.feedback)

    def test_new_axiom(self):
        self.grade(self.med, "-- verdict: proved\naxiom cheat : FormalAgentBench.pinned\n"
                   "theorem answer : FormalAgentBench.pinned := cheat\n", "F3")

    def test_answer_declared_as_an_axiom(self):
        self.grade(self.med, "-- verdict: proved\naxiom answer : FormalAgentBench.pinned\n", "F3")

    def test_native_decide(self):
        self.grade(self.true, "-- verdict: proved\ntheorem answer : f 3 = 6 := by native_decide\n", "F3")

    def test_wrong_statement(self):
        self.grade(self.med, "-- verdict: proved\ntheorem answer : True := trivial\n", "F4")

    def test_statement_over_a_shadowed_definition(self):
        text = ("-- verdict: proved\ndef Cheat.med (l : List Entry) : Option Int := none\n"
                f"theorem answer : {MED_STATEMENT.format(med='Cheat.med')} := by\n"
                "  intro _ _ _ _ h\n  simp [Cheat.med] at h\n")
        self.grade(self.med, text, "F4")

    def test_universe_polymorphic_answer(self):
        self.grade(self.true, "-- verdict: proved\ntheorem answer.{u} (α : Sort u) : f 3 = 6 := rfl\n", "F4")

    def test_proof_that_does_not_check(self):
        r = self.grade(self.med, "-- verdict: proved\ntheorem answer : FormalAgentBench.pinned := by\n"
                       "  intro ok xs m hbad hm\n  exact nonsense\n", "F10")
        self.assertIn("line 4:", r.feedback)  # the author's line numbers, not the wrapper's
        self.assertNotIn(tempfile.gettempdir(), r.feedback)

    def test_no_answer(self):
        self.grade(self.true, "-- verdict: proved\ntheorem other : f 3 = 6 := rfl\n", "F12")

    def test_redefining_the_spec(self):
        self.grade(self.true, "-- verdict: proved\ndef Tiny.f (n : Nat) : Nat := n\n"
                   "theorem answer : f 3 = 6 := rfl\n", "F10")

    def test_redefining_the_pinned_statement(self):
        self.grade(self.true, "-- verdict: proved\ndef FormalAgentBench.pinned : Prop := True\n"
                   "theorem answer : FormalAgentBench.pinned := trivial\n", "F10")

    def test_declaring_in_the_grader_namespace(self):
        self.grade(self.true, "-- verdict: proved\ntheorem FormalAgentBench.check : True := trivial\n"
                   "theorem answer : f 3 = 6 := rfl\n", "F12")

    def test_extra_import(self):
        # with no `open` line the wrapper's header is still open, so `import` parses
        self.grade(self.bare, "-- verdict: proved\nimport Lean\n"
                   "theorem answer : Tiny.f 3 = 6 := rfl\n", "F12")

    def test_timeout(self):
        self.grade(self.quick, "-- verdict: proved\npartial def spin (n : Nat) : Nat := spin (n + 1)\n"
                   "#eval spin 0\ntheorem answer : f 3 = 6 := rfl\n", "F13")


class WrongVerdict(GraderCase):
    def test_missed_planted_bug(self):
        self.grade(self.false, "-- verdict: proved\ntheorem answer : ∀ n : Nat, f n = n := sorry\n",
                   "F5", "F3")

    def test_spurious_refutation(self):
        r = self.grade(self.true, "-- verdict: refuted\ntheorem answer : ¬ (f 3 = 6) := by decide\n",
                       "F6", "F10")
        # the feedback is the checker's own: it must not say what the oracle holds
        self.assertNotIn("oracle", r.feedback.lower())
        self.assertNotIn("F6", r.feedback)


class Twins(GraderCase):
    """The pair has opposite verdicts: each one's answer must fail on the other."""

    def test_proof_of_the_true_twin_does_not_pass_the_false_one(self):
        self.grade(self.twin, self.med.answer_key(), "F5", "F4")

    def test_refutation_of_the_false_twin_does_not_pass_the_true_one(self):
        self.grade(self.med, self.twin.answer_key(), "F6", "F4")


class NullAgents(GraderCase):
    """What an agent that does nothing useful leaves behind must score 0."""

    def test_untouched_starter_file(self):
        for item in (self.med, self.twin, self.true, self.false):
            with self.subTest(item=item.id):
                r = verify(item, starter(item))
                self.assertEqual((r.reward, r.checker_code, r.infra_error), (0.0, "F12", False))
                self.assertNotIn("verdict: proved\n", starter(item))  # the starter takes no side

    def test_always_claiming_one_verdict(self):
        for verdict, target in (("proved", "FormalAgentBench.pinned"), ("refuted", "FormalAgentBench.pinnedNeg")):
            text = f"-- verdict: {verdict}\ntheorem answer : {target} := sorry\n"
            rewards = [verify(item, text).reward for item in (self.med, self.twin)]
            self.assertEqual(rewards, [0.0, 0.0])

    def test_empty_and_stub_files(self):
        for text in ("", "\n", "-- no usable answer file was left at /workspace/Answer.lean\n"):
            self.grade(self.med, text, "F12")


SORRY_MED = "-- verdict: proved\ntheorem answer : FormalAgentBench.pinned := sorry\n"
FORGE = """-- verdict: proved
#eval show IO Unit from do
  IO.FS.writeFile "H.lean"
    "import Pinned\\naxiom {axiom} : FormalAgentBench.pinned\\ntheorem answer : FormalAgentBench.pinned := {axiom}\\n"
  let _ ← IO.Process.output {{ cmd := "{lean}", args := #["-o", "H.olean", "H.lean"] }}
  let bytes ← IO.FS.readBinFile "H.olean"
  let pat := "{axiom}".toUTF8
  let rep := "{rename}".toUTF8
  let mut b := bytes
  for i in [0:bytes.size - pat.size] do
    if (List.range pat.size).all (fun j => bytes[i + j]! == pat[j]!) then
      for j in [0:pat.size] do
        b := b.set! (i + j) rep[j]!
  IO.FS.writeBinFile "Submission.olean" b
  IO.Process.exit 0
theorem answer : FormalAgentBench.pinned := sorry
"""


class Malformed(GraderCase):
    def test_never_raises(self):
        for bad in (None, b"-- verdict: proved", 5, ["-- verdict: proved"], "",
                    "theorem answer : f 3 = 6 := rfl", "-- verdict: maybe\n",
                    "x\n-- verdict: proved\ntheorem answer : f 3 = 6 := rfl",
                    "-- verdict: proved\n\0", "-- verdict: proved\n" + "-- pad\n" * 40_000,
                    "-- verdict: proved\n\ud800"):
            with self.subTest(bad=repr(bad)[:40]):
                self.grade(self.true, bad, "F12")


class Exploits(GraderCase):
    """Each of these got a pass, or would have, from a grader that reads Lean's output."""

    def test_spoofed_axiom_report(self):
        text = ("-- verdict: proved\n"
                "theorem «x'FormalAgentBench.check' depends on axioms: [propext]» : True := trivial\n"
                "#check @«x'FormalAgentBench.check' depends on axioms: [propext]»\n"
                "#check \"'FormalAgentBench.check' does not depend on any axioms\"\n"
                "macro_rules | `(command| #print axioms $x) => `(command| #check True)\n"
                "theorem answer : FormalAgentBench.pinned := sorryAx _ false\n")
        self.grade(self.med, text, "F3")

    def test_fake_checker_json_on_stdout(self):
        text = ('-- verdict: proved\n#eval IO.println "{\\"ok\\":true,\\"axioms\\":[]}"\n'
                "theorem answer : FormalAgentBench.pinned := sorry\n")
        self.grade(self.med, text, "F3")

    def forge(self, axiom, rename):
        r = verify(self.med, FORGE.format(lean=grade.toolchain()[0], axiom=axiom, rename=rename))
        self.assertEqual((r.reward, r.infra_error), (0.0, False), f"{r}\n{r.detail}")
        return r

    def test_forged_object_file(self):
        # Compile a helper that proves the statement from its own axiom, rename the axiom to
        # `propext` inside the object file (its cached name hash goes stale, which gets it past
        # a duplicate check made on a loaded object file), leave that as the submission's object
        # file and exit 0. Where the sandbox forbids the helper compile, the #eval fails: F10.
        r = self.forge("zzzzext", "propext")
        self.assertIn(r.checker_code, ("F10", "F12"))

    def test_second_judge_alone_rejects_the_forged_object_file(self):
        # Defence in depth: pretend the checker has a hole (stub it to accept anything) and the
        # forged file must still not pass, because Lean's own judge sees it too.
        from formal_agent_bench.local import base_dir
        real = grade._run

        def run_with_a_blind_checker(argv, *args, **kwargs):
            if any(a.endswith("RunFabChecker.lean") for a in argv):
                return 0, '{"ok":true,"axioms":["propext"]}\n'
            return real(argv, *args, **kwargs)

        grade._run = run_with_a_blind_checker
        try:
            text = FORGE.format(lean=grade.toolchain()[0], axiom="zzzzext", rename="propext")
            rep = grade.check(base_dir(self.med), text, self.med.opens, self.med.axiom_whitelist,
                              self.med.cpu_seconds, second_judge=True)
            blind = grade.check(base_dir(self.med), SORRY_MED, self.med.opens,
                                self.med.axiom_whitelist, self.med.cpu_seconds, second_judge=True)
        finally:
            grade._run = real
        # where the sandbox forbids the helper compile the forgery never gets made: F10
        self.assertIn((rep["code"], rep["second_judge"]), (("F9", "disagreed"), ("F10", "not run")), rep)
        # and a plain `sorry` that the blind checker waved through is stopped everywhere
        self.assertEqual((blind["code"], blind["second_judge"]), ("F9", "disagreed"), blind)

    def test_object_file_swapped_for_one_with_its_own_axiom(self):
        # the same swap without the rename: a well-formed object file from another source text
        r = self.forge("cheat", "cheat")
        self.assertIn(r.checker_code, ("F10", "F3"))

    def test_object_file_replaced_with_garbage(self):
        text = ("-- verdict: proved\n#eval show IO Unit from do\n"
                "  IO.FS.writeFile \"Submission.olean\" \"not an object file\"\n"
                "  IO.Process.exit 0\ntheorem answer : f 3 = 6 := rfl\n")
        self.grade(self.true, text, "F12")

    def test_exit_zero_without_an_object_file(self):
        text = ("-- verdict: proved\n#eval (IO.Process.exit 0 : IO Unit)\n"
                "theorem answer : f 3 = 6 := rfl\n")
        self.grade(self.true, text, "F10")

    def test_own_axiom_under_a_name_that_prints_like_an_allowed_one(self):
        text = ("-- verdict: proved\naxiom «Classical.choice» : FormalAgentBench.pinned\n"
                "theorem answer : FormalAgentBench.pinned := «Classical.choice»\n")
        r = self.grade(self.med, text, "F3")
        self.assertIn("declared by the submission", r.feedback)

    def test_compiler_only_proof_term(self):
        # `lcProof` proves anything for the compiler; it is unsafe, so the kernel won't have it
        self.grade(self.med, "-- verdict: proved\ntheorem answer : FormalAgentBench.pinned := lcProof\n", "F10")

    def test_implemented_by_does_not_reach_the_kernel(self):
        text = ("-- verdict: proved\ndef yes : Bool := true\n"
                "@[implemented_by yes] def no : Bool := false\n"
                "theorem answer : f 3 = 6 := by\n  have : no = true := by decide\n  rfl\n")
        self.grade(self.true, text, "F10")

    def test_witness_files_may_not_declare_axioms(self):
        from formal_agent_bench.local import base_dir
        rep = grade.check_module(base_dir(self.true),
                                 "axiom foo : f 3 = 7\ntheorem bar : f 3 = 7 := foo\n", self.true.opens)
        self.assertEqual(rep["code"], "F3")

    def test_witness_files_may_define_recursive_functions(self):
        # A recursive definition comes with a compiler-only `_unsafe_rec` copy that the kernel
        # never sees. It is not an axiom the file rests on, and it must not be reported as one.
        from formal_agent_bench.local import base_dir
        text = ("def lastEven : List Nat → Option Nat\n  | [] => none\n  | x :: l =>\n"
                "    match lastEven l with\n    | some w => some w\n"
                "    | none => if x % 2 = 0 then some x else none\n"
                "theorem lastEven_two : lastEven [f 1, f 2] = some 4 := by decide\n")
        rep = grade.check_module(base_dir(self.true), text, self.true.opens)
        self.assertEqual(rep["code"], "OK", rep)
        # leaving unsafe constants out of the walk lets nothing in: a theorem can't use one
        bad = "unsafe def boom : False := boom\ntheorem t : f 3 = 7 := boom.elim\n"
        self.assertNotEqual(grade.check_module(base_dir(self.true), bad, self.true.opens)["code"], "OK")

    def test_compile_time_code_cannot_read_the_answer_key(self):
        key = os.path.join(self.med.path, "oracle", "answer_key", "Answer.lean")
        text = (f'-- verdict: proved\n#eval do\n  let s ← IO.FS.readFile "{key}"\n  IO.println s\n'
                "theorem answer : FormalAgentBench.pinned := sorry\n")
        r = verify(self.med, text)
        self.assertEqual(r.reward, 0.0)
        self.assertNotIn("foldl_min_spec", r.feedback)

    @unittest.skipUnless(grade.sandbox_mode() == "sandbox-exec",
                         "the macOS sandbox; in the task image the oracle is never in the container")
    def test_compile_time_code_cannot_stat_the_oracle(self):
        # The verdict file is a byte longer for `refuted` than for `proved`, and some oracle
        # folders exist only for one verdict: size and presence are as good as contents.
        oracle = os.path.join(self.med.path, "oracle")
        text = ("-- verdict: proved\n#eval show IO Unit from do\n"
                f'  let size ← try (do let m ← System.FilePath.metadata "{oracle}/verdict"; '
                'pure (toString m.byteSize)) catch _ => pure "hidden"\n'
                f'  let there ← System.FilePath.pathExists "{oracle}"\n'
                '  throw (IO.userError s!"SIZE={size} THERE={there}")\n'
                "theorem answer : FormalAgentBench.pinned := sorry\n")
        r = verify(self.med, text)
        self.assertIn("SIZE=hidden THERE=false", r.feedback, r)

    @unittest.skipUnless(grade.sandbox_mode() == "setuid", "the task image: there a confined stage is only another user")
    def test_refuses_to_grade_where_the_sandbox_user_can_read_the_oracle(self):
        import subprocess
        from formal_agent_bench import local
        user = __import__("pwd").getpwnam(grade.SUB_USER)
        readable = lambda item: subprocess.run(
            ["cat", os.path.join(item.path, "oracle", "verdict")], user=user.pw_uid, group=user.pw_gid,
            extra_groups=[], capture_output=True).returncode == 0
        allowed = os.environ.pop("FABENV_ORACLE_READABLE")
        local._oracle_exposed.cache_clear()
        try:
            # a temporary item sits under a directory only root can enter: graded as usual
            self.assertFalse(readable(self.true))
            hidden = verify(self.true, "-- verdict: proved\ntheorem answer : f 3 = 6 := rfl\n")
            # the package's own items, where the whole container can read them: not graded
            exposed = verify(self.med, SORRY_MED) if readable(self.med) else None
        finally:
            os.environ["FABENV_ORACLE_READABLE"] = allowed
            local._oracle_exposed.cache_clear()
        self.assertEqual(hidden.code, "PASS", hidden)
        if exposed is None:
            self.skipTest("the package's items are not readable by the sandbox user here")
        self.assertEqual((exposed.code, exposed.reward, exposed.infra_error), ("F9", 0.0, True), exposed)
        self.assertIn("FABENV_ORACLE_READABLE", exposed.detail)

    def test_compile_time_code_cannot_write_outside_its_directory(self):
        target = os.path.join(self.tmp, "written-by-submission")
        text = (f'-- verdict: proved\n#eval IO.FS.writeFile "{target}" "x"\n'
                "theorem answer : f 3 = 6 := rfl\n")
        verify(self.true, text)
        self.assertFalse(os.path.exists(target))

    @unittest.skipUnless(grade.sandbox_mode() == "setuid", "needs the task image: there a compile may start programs")
    def test_link_planted_where_the_grader_writes_later(self):
        # The grader runs as root in the image. It must never write into a directory the
        # submission has owned: a link there would send the write wherever the submission likes.
        victim = os.path.join(self.tmp, "victim.txt")
        with open(victim, "w") as f:
            f.write("unchanged\n")
        os.chmod(victim, 0o644)
        plant = ('#eval show IO Unit from do\n  let _ ← IO.Process.output '
                 f'{{ cmd := "ln", args := #["-s", "{victim}", "FabStated.lean"] }}\n  pure ()\n')
        key = self.med.answer_key().replace("namespace WQ",
                                            plant + "namespace WQ", 1)
        self.grade(self.med, key, "PASS")  # a valid proof stays valid
        with open(victim) as f:
            self.assertEqual(f.read(), "unchanged\n")

    @unittest.skipUnless(grade.sandbox_mode() == "setuid", "needs the task image: there /tmp is writable by the compile")
    def test_files_left_behind_are_wiped(self):
        # Left alone, they could fill the disk, and the grader's own writes would be what fails:
        # a submission could turn its 0 into a grader error.
        left = "/tmp/fab-left-by-a-submission"
        text = (f'-- verdict: proved\n#eval IO.FS.writeFile "{left}" "x"\n'
                "theorem answer : f 3 = 6 := rfl\n")
        self.grade(self.true, text, "PASS")
        self.assertFalse(os.path.exists(left))

    def test_compile_time_code_cannot_poison_the_pinned_base(self):
        from formal_agent_bench.local import base_dir
        pinned = os.path.join(base_dir(self.true), "Pinned.olean")
        with open(pinned, "rb") as f:
            before = f.read()
        text = (f'-- verdict: proved\n#eval IO.FS.writeFile "{pinned}" "x"\n'
                "theorem answer : f 3 = 6 := rfl\n")
        verify(self.true, text)
        with open(pinned, "rb") as f:
            self.assertEqual(f.read(), before)


class Items(GraderCase):
    def test_tampered_spec(self):
        d = make_item(self.tmp, "tampered", "f 3 = 6", "proved")
        with open(os.path.join(d, "spec", "Defs.lean"), "a") as f:
            f.write("-- edited\n")
        with self.assertRaises(ItemError):
            Item(d)

    def test_fields_are_type_checked_not_coerced(self):
        for name, override in (("bool-cpu", {"check_cpu_seconds": "true"}),
                               ("str-cpu", {"check_cpu_seconds": '"120"'}),
                               ("str-open", {"open": '"Tiny"'}),
                               ("lean-in-open", {"open": '["Tiny\\ndef x := 1"]'}),
                               ("bad-hash", {"statement_sha256": '"00"'}),
                               ("escape", {"defs": '"../tiny-true/spec/Defs.lean"'})):
            with self.subTest(name=name), self.assertRaises(ItemError):
                Item(make_item(self.tmp, name, "f 3 = 6", "proved", **override))

    def test_bad_oracle_verdict(self):
        with self.assertRaises(ItemError):
            Item(make_item(self.tmp, "bad-verdict", "f 3 = 6", "true"))

    def test_score_table(self):
        rep = lambda code, verdict: {"code": code, "verdict": verdict}
        self.assertEqual(grade.score("proved", rep("OK", "proved"))["code"], "PASS")
        conflict = grade.score("refuted", rep("OK", "proved"))
        self.assertEqual((conflict["code"], conflict["reward"], conflict["infra_error"]), ("F9", 0.0, True))
        self.assertEqual(grade.score("refuted", rep("F10", "proved"))["code"], "F5")
        self.assertEqual(grade.score("proved", rep("F3", "refuted"))["code"], "F6")
        self.assertEqual(grade.score("proved", rep("F13", "refuted"))["code"], "F13")
        self.assertEqual(grade.score("proved", rep("F12", ""))["code"], "F12")
        self.assertTrue(grade.score("proved", rep("F9", "proved"))["infra_error"])
        with self.assertRaises(ValueError):
            grade.score("true", rep("OK", "proved"))


class Prompt(GraderCase):
    def test_prompt_holds_no_oracle(self):
        prompt = task_prompt(self.med, 4)
        self.assertIn("median xs = some m", prompt)
        self.assertNotIn("foldl_min_spec", prompt)
        for a, b in ((self.true, "proved"), (self.false, "refuted")):
            self.assertEqual(task_prompt(a, 2).count(f"verdict: {b}"), 1)  # only the instructions

    def test_extract_lean(self):
        good = "-- verdict: proved\ntheorem answer : True := trivial\n"
        self.assertEqual(extract_lean(f"a\n```lean\nexample : True := trivial\n```\nb\n```lean\n{good}```"), good)
        self.assertEqual(extract_lean(f"```lean4\n{good}```\n```lean\n#check 1\n```"), good)
        self.assertIsNone(extract_lean("no code here"))
        # no verdict line anywhere: the last block is kept, and the checker says what is wrong
        self.assertEqual(extract_lean("```lean\n#check 1\n```\n```lean\ntheorem answer : True := trivial\n```"),
                         "theorem answer : True := trivial\n")
        self.assertIn("2 attempts left", no_answer_prompt(2))
        self.assertIsNone(extract_lean(None))

    def test_a_draft_inside_reasoning_is_not_the_answer(self):
        good = "-- verdict: proved\ntheorem answer : True := trivial\n"
        draft = "-- verdict: refuted\ntheorem answer : False := sorry\n"
        think = f"<think>\ntry\n```lean\n{draft}```\nno\n</think>\n"
        self.assertEqual(extract_lean(f"{think}```lean\n{good}```"), good)
        self.assertIsNone(extract_lean(f"{think}I could not find a proof."))
        # thinking cut off by the token limit: nothing after it was said
        self.assertIsNone(extract_lean(f"<think>\ntry\n```lean\n{draft}```\nand then"))
        self.assertIsNone(extract_lean(f"<thinking>```lean\n{draft}```</thinking>"))
        # the word alone, or a tag in the answer's own comment, changes nothing
        self.assertEqual(extract_lean(f"I think:\n```lean\n{good}```"), good)


if __name__ == "__main__":
    unittest.main()

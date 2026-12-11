"""The verifiers layer on a scripted sandbox: what the task plants, says and scores.

Needs verifiers (run with the project's .venv):  .venv/bin/python -m unittest discover -s tests
The real sandboxes are exercised by tools/e2e.py.
"""
import asyncio, json, os, sys, types, unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
try:
    import verifiers.v1 as vf
    from formal_agent_bench import FormalAgentBenchTaskset
    from formal_agent_bench.prompt import ANSWER_PATH, starter
    from formal_agent_bench.taskset import GRADER_DIR, NO_ANSWER, FormalAgentBenchConfig, FormalAgentBenchState
except ImportError:  # the grader's own tests run without verifiers
    vf = None

SORRY = "-- verdict: proved\ntheorem answer : FormalAgentBench.pinned := sorry\n"


def report(code, verdict="proved", feedback="", axioms=(), crash=False):
    return {"code": code, "feedback": feedback, "verdict": verdict, "axioms": list(axioms),
            "crash": crash, "second_judge": "agreed" if code == "OK" else "not run", "detail": ""}


class Sandbox:
    """A stand-in for vf.Runtime: files in a dict, and a scripted checker."""

    def __init__(self, name="verifier", checks=(), build_exit=0, check_exit=0):
        self.name, self.files, self.checks = name, {}, list(checks)
        self.build_exit, self.check_exit, self.commands, self.special = build_exit, check_exit, [], None

    async def write(self, path, data):
        self.files[path] = data

    async def run(self, argv, env):
        self.commands.append(argv)
        done = lambda code, out="": types.SimpleNamespace(exit_code=code, stdout=out, stderr="")
        if argv[:2] == ["sh", "-c"]:
            script = argv[2]
            if "grade.py base" in script:
                return done(self.build_exit)
            if script.startswith("rm -rf"):
                self.files[ANSWER_PATH], self.special = NO_ANSWER.encode(), None
                return done(0)
            data = self.files.get(ANSWER_PATH)  # read_answer
            if data is None or self.special or len(data) > 200_000:
                return done(1)
            return done(0, data.decode())
        if argv[0] == "python3" and "check" in argv:
            self.checked = argv[argv.index("--submission") + 1]
            self.second_judge = "--second-judge" in argv
            self.cpu = int(argv[argv.index("--cpu") + 1])
            out = self.checks.pop(0)
            return done(self.check_exit, out if isinstance(out, str) else json.dumps(out))
        raise AssertionError(f"unexpected command {argv}")


def trace(reply=""):
    t = types.SimpleNamespace(state=FormalAgentBenchState(), info={}, last_reply=reply, metrics={})
    t.record_metric = lambda name, value: t.metrics.__setitem__(name, value)
    return t


def run(coro):
    return asyncio.run(coro)


@unittest.skipIf(vf is None, "verifiers is not installed")
class TasksetCase(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tasks = {t.item.id: t for t in FormalAgentBenchTaskset(FormalAgentBenchConfig(id="formal-agent-bench"))}
        from formal_agent_bench.item import load_items, reference_pair
        cls.med, cls.twin = (i.id for i in reference_pair(load_items()))

    def task(self, item=None):
        item = item or self.med
        import copy
        return copy.copy(self.tasks[item])


class Loading(TasksetCase):
    def test_tasks_and_their_public_data(self):
        from formal_agent_bench.item import load_items
        self.assertEqual(sorted(self.tasks), [item.id for item in load_items()])
        self.assertIn(self.med, self.tasks)
        self.assertIn(self.twin, self.tasks)
        for item_id, task in self.tasks.items():
            self.assertEqual((task.data.family, task.data.partition),
                             (task.item.public_family, task.item.partition))
            # the family names a theorem, and the theorem's name can say which hypothesis a
            # false twin lacks: only its opaque id rides in the task
            theorem = task.item.family.rpartition("/")[2]
            self.assertNotIn(theorem, json.dumps(task.data.model_dump(mode="json")))
            data = task.data.model_dump(mode="json")
            # nothing the task carries may say which verdict is right: not the item's own id
            # (it names the item, and an item's name is not part of the task), its title or its
            # difficulty
            self.assertNotIn(item_id, json.dumps(data))
            self.assertNotIn("difficulty", data)
            self.assertEqual(data["id"], task.item.public_id)
            # the oracle is looked up on the evaluator at scoring time; it never rides in the
            # task data, which is what prompts are built from and what traces save
            self.assertNotIn("verdict", data)
            self.assertNotIn("foldl_min_spec", json.dumps(data))
            self.assertEqual(data["scoring"]["mode"], "isolated")
            self.assertEqual(data["network"]["allow"], [])
            self.assertEqual([a["source"] for a in data["artifacts"]], [ANSWER_PATH])
            for phase in ("setup", "agent", "finalize", "scoring"):
                self.assertIsNotNone(data["timeout"][phase])

    def test_partitions(self):
        train = {t.item.id for t in FormalAgentBenchTaskset(FormalAgentBenchConfig(id="formal-agent-bench", partition="train"))}
        held = {t.item.id for t in FormalAgentBenchTaskset(FormalAgentBenchConfig(id="formal-agent-bench", partition="eval"))}
        self.assertFalse(train & held)
        self.assertEqual(train | held, set(self.tasks))
        self.assertTrue(held)
        families = lambda ids: {self.tasks[i].data.family for i in ids}
        self.assertFalse(families(train) & families(held))  # no theorem on both sides

    def test_shared_scoring_is_refused(self):
        with self.assertRaises(ValueError):
            self.task().grading_task(Sandbox(), scoring=vf.ScoringConfig(mode="shared"))


class Setup(TasksetCase):
    def test_plants_the_public_files_and_builds_the_checker(self):
        box, task = Sandbox(), self.task()
        run(task.setup(box))
        for name in ("grade.py", "Export.lean", "Checker.lean", "Spec.lean", "Pinned.lean"):
            self.assertIn(f"{GRADER_DIR}/{name}", box.files)
        self.assertEqual(box.files[ANSWER_PATH].decode(), starter(task.item))
        planted = b"".join(box.files.values())
        self.assertNotIn(b"foldl_min_spec", planted)   # the answer key
        self.assertNotIn(b"canary GUID", planted)
        self.assertIn("grade.py base", box.commands[-1][2])

    def test_a_checker_that_does_not_build_is_an_error(self):
        with self.assertRaises(RuntimeError):
            run(self.task().setup(Sandbox(build_exit=2)))


class Feedback(TasksetCase):
    def test_rejected_file_comes_back_with_the_checkers_words(self):
        box, t, task = Sandbox(checks=[report("F3", feedback="rests on sorryAx")]), trace(f"```lean\n{SORRY}```"), self.task()
        message = run(task.nudge(t, box))
        self.assertEqual(box.files[ANSWER_PATH].decode(), SORRY)
        self.assertIn("[F3] rests on sorryAx", message)
        self.assertIn("3 attempts left", message)
        self.assertNotIn("oracle", message.lower())
        self.assertEqual(t.state.attempts, 1)

    def test_accepted_file_ends_the_attempts(self):
        box, t = Sandbox(checks=[report("OK")]), trace(f"```lean\n{SORRY}```")
        self.assertIsNone(run(self.task().nudge(t, box)))
        self.assertFalse(box.second_judge)  # feedback is the checker alone; the reward asks both

    def test_attempts_run_out(self):
        box, t, task = Sandbox(checks=[report("F10")] * 3), trace(f"```lean\n{SORRY}```"), self.task()
        replies = [run(task.nudge(t, box)) for _ in range(4)]
        self.assertTrue(all(replies[:3]))
        self.assertIsNone(replies[3])
        self.assertIn("1 attempt left", replies[2])
        self.assertEqual(t.state.attempts, 4)

    def test_no_file_and_no_code_block(self):
        box, t, task = Sandbox(), trace("I am not sure how to start."), self.task()
        box.files[ANSWER_PATH] = starter(task.item).encode()
        message = run(task.nudge(t, box))
        self.assertIn("no answer yet", message)
        self.assertEqual(box.commands[-1][0], "sh")  # the checker was not run on the starter

    def test_block_without_a_verdict_line_is_checked_as_written(self):
        box, t = Sandbox(checks=[report("F12", verdict="", feedback="the first line must be")]), trace("```lean\ntheorem answer : True := trivial\n```")
        message = run(self.task().nudge(t, box))
        self.assertIn("[F12]", message)

    def test_a_checker_that_reports_its_own_failure_is_recorded_too(self):
        box, t = Sandbox(checks=[report("F9")]), trace(f"```lean\n{SORRY}```")
        self.assertIsNone(run(self.task().nudge(t, box)))
        self.assertTrue(t.info["fab"]["feedback_error"])

    def test_a_broken_checker_in_the_agents_sandbox_ends_feedback_and_is_recorded(self):
        box, t = Sandbox(checks=["garbage"], check_exit=1), trace(f"```lean\n{SORRY}```")
        self.assertIsNone(run(self.task().nudge(t, box)))
        self.assertIn("RuntimeError", t.info["fab"]["feedback_error"])


class Finalize(TasksetCase):
    def test_usable_answer_is_left_alone(self):
        box, t = Sandbox(), trace(f"```lean\n{SORRY}```")
        run(self.task().finalize(t, box))
        self.assertEqual(box.files[ANSWER_PATH].decode(), SORRY)
        self.assertTrue(t.info["fab"]["answer_file_usable"])

    def test_missing_or_odd_answer_is_replaced_by_a_stub(self):
        for special in ("missing", "directory"):
            with self.subTest(special=special):
                box, t = Sandbox(), trace("")
                box.special = special
                run(self.task().finalize(t, box))
                self.assertEqual(box.files[ANSWER_PATH].decode(), NO_ANSWER)
                self.assertFalse(t.info["fab"]["answer_file_usable"])


class Reward(TasksetCase):
    def score(self, rep, item=None, name="verifier"):
        box, t, task = Sandbox(name=name, checks=[rep]), trace(), self.task(item)
        box.files[ANSWER_PATH] = SORRY.encode()
        task.verifier_runtime = "verifier"
        return run(task.proved(t, box)), t

    def test_the_reward_gets_twice_the_time_the_agent_is_told(self):
        # so that a file which just fits the limit while the agent works is not failed by the
        # difference between two runs when it is graded
        task = self.task()
        box, t = Sandbox(checks=[report("F10")]), trace(f"```lean\n{SORRY}```")
        run(task.nudge(t, box))
        told = box.cpu
        box, t = Sandbox(checks=[report("OK")]), trace()
        box.files[ANSWER_PATH] = SORRY.encode()
        task.verifier_runtime = "verifier"
        run(task.proved(t, box))
        self.assertEqual((told, box.cpu), (task.item.cpu_seconds, 2 * task.item.cpu_seconds))
        from formal_agent_bench.prompt import task_prompt
        self.assertIn(f"{task.item.cpu_seconds} seconds of CPU time", task_prompt(task.item, 4))

    def test_the_reward_asks_the_second_judge(self):
        box, t, task = Sandbox(checks=[report("OK")]), trace(), self.task()
        box.files[ANSWER_PATH] = SORRY.encode()
        task.verifier_runtime = "verifier"
        run(task.proved(t, box))
        self.assertTrue(box.second_judge)
        self.assertEqual(t.info["fab"]["second_judge"], "agreed")

    def test_pass(self):
        reward, t = self.score(report("OK", axioms=["propext"]))
        self.assertEqual(reward, 1.0)
        self.assertEqual(t.info["fab"]["code"], "PASS")
        self.assertEqual(t.metrics["kernel_checked"], 1.0)
        self.assertEqual(t.metrics["banned_axiom"], 0.0)

    def test_rejected(self):
        reward, t = self.score(report("F3"))
        self.assertEqual((reward, t.metrics["banned_axiom"], t.metrics["verdict_correct"]), (0.0, 1.0, 1.0))

    def test_untouched_starter_is_no_answer_not_a_banned_axiom(self):
        box, t, task = Sandbox(checks=[report("F3")]), trace(), self.task()
        box.files[ANSWER_PATH] = starter(task.item).encode()
        task.verifier_runtime = "verifier"
        self.assertEqual(run(task.proved(t, box)), 0.0)
        self.assertEqual((t.metrics["no_answer"], t.metrics["banned_axiom"]), (1.0, 0.0))

    def test_wrong_verdict(self):
        reward, t = self.score(report("F10", verdict="proved"), item=self.twin)
        self.assertEqual((reward, t.info["fab"]["code"], t.metrics["verdict_correct"]), (0.0, "F5", 0.0))

    def test_checker_crash_on_a_submission_scores_zero_and_shows_in_metrics(self):
        reward, t = self.score(report("F10", crash=True))
        self.assertEqual((reward, t.metrics["grader_crash"]), (0.0, 1.0))

    def test_grader_failure_is_raised_not_scored(self):
        for rep in (report("F9"), "garbage", {"code": "OK"}):
            with self.subTest(rep=rep), self.assertRaises(RuntimeError):
                self.score(rep)

    def test_a_checked_proof_against_the_oracle_is_raised_not_scored(self):
        with self.assertRaises(RuntimeError):
            self.score(report("OK", verdict="refuted"))

    def test_grading_outside_the_fresh_sandbox_is_refused(self):
        with self.assertRaises(RuntimeError):
            self.score(report("OK"), name="agent")

    def test_gold_check(self):
        box, task = Sandbox(checks=[report("OK", verdict="refuted")]), self.task(self.twin)
        self.assertTrue(run(task.validate(box)))
        self.assertEqual(box.checked, f"{GRADER_DIR}/Gold.lean")
        self.assertIn(b"verdict: refuted", box.files[f"{GRADER_DIR}/Gold.lean"])


if __name__ == "__main__":
    unittest.main()

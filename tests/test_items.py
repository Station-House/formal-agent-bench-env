"""The item set as a whole: balance, pairing, partitions, and what a prompt may contain.

Fast (no Lean): python3 -m unittest tests.test_items
Whether each answer key passes is `tools/check_item.py`; whether each item matches the library is
`tools/make_items.py check`.
"""
import glob, os, re, sys, tomllib, unittest
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from formal_agent_bench.item import PARTITIONS, hypotheses, load_items
from formal_agent_bench.prompt import starter, task_prompt

CANARY = "9993b140-3074-45a0-a30f-26b1d547b822"  # the FormalAgentBench public canary


class ItemSet(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items = load_items()
        cls.by_id = {item.id: item for item in cls.items}

    def test_verdicts_are_balanced(self):
        counts = Counter(item.verdict for item in self.items)
        share = max(counts.values()) / len(self.items)
        self.assertLessEqual(share, 0.6, f"always claiming one verdict would be right {share:.0%} of the time: {counts}")
        for partition in PARTITIONS:
            part = Counter(item.verdict for item in self.items if item.partition == partition)
            self.assertLessEqual(max(part.values()) / sum(part.values()), 0.65, (partition, part))

    def test_every_false_item_has_a_true_twin_in_its_family(self):
        # A true item may stand alone (a theorem with no hypothesis to drop has no false twin);
        # a false one never does.
        self.assertEqual([i.id for i in self.items if i.verdict == "refuted" and not i.twin], [])
        for item in self.items:
            if not item.twin:
                continue
            with self.subTest(item=item.id):
                self.assertIn(item.twin, self.by_id)
                twin = self.by_id[item.twin]
                self.assertNotEqual(twin.verdict, item.verdict)
                self.assertEqual(twin.family, item.family)
                self.assertEqual(twin.defs, item.defs)       # same spec
                self.assertEqual(twin.system, item.system)   # same context
                self.assertNotEqual(twin.statement, item.statement)

    def test_no_train_oracle_proves_an_eval_theorem(self):
        # Answer keys and witnesses carry only the lemmas their own proofs use, so training on the
        # `train` oracles (a warm start on gold answers, say) never shows an `eval` proof.
        def source(item):
            with open(os.path.join(item.path, "item.toml"), "rb") as f:
                return tomllib.load(f).get("source_theorem", "").rpartition(".")[2]
        held = {source(i) for i in self.items if i.partition == "eval"} - {""}
        self.assertTrue(held)
        for item in self.items:
            if item.partition != "train":
                continue
            for path in glob.glob(os.path.join(item.path, "oracle", "**", "*"), recursive=True):
                if os.path.isdir(path):
                    continue
                with open(path, encoding="utf-8") as f:
                    text = f.read()
                named = {n for n in held if re.search(rf"(?<![A-Za-z0-9_'.]){re.escape(n)}(?![A-Za-z0-9_'])", text)}
                with self.subTest(file=os.path.relpath(path, item.path), item=item.id):
                    self.assertEqual(named, set())   # not proved, not even mentioned

    def test_every_item_with_hypotheses_has_both_vacuity_witnesses(self):
        # The witnesses come from source/WQ/Witness and the generator fails if one doesn't check,
        # so a missing file here means a witness was never written.
        for item in self.items:
            if hypotheses(item.statement) == 0:
                continue
            for side in ("model/Model.lean", "property/Property.lean"):
                with self.subTest(item=item.id, side=side):
                    self.assertTrue(os.path.isfile(os.path.join(item.path, "oracle", "vacuity", side)))

    def test_every_item_carries_the_public_canary(self):
        for item in self.items:
            for rel in ("item.toml", "policy.toml", "properties.md", "oracle/answer_key/Answer.lean"):
                with self.subTest(item=item.id, file=rel), open(os.path.join(item.path, rel), encoding="utf-8") as f:
                    self.assertIn(CANARY, f.read())

    def test_families_are_not_split_across_partitions(self):
        partitions = defaultdict(set)
        for item in self.items:
            partitions[item.family].add(item.partition)
        self.assertEqual([f for f, p in partitions.items() if len(p) > 1], [])
        held = {f for f, p in partitions.items() if p == {"eval"}}
        self.assertGreaterEqual(len(held), 8)
        self.assertGreaterEqual(len(partitions) - len(held), 16)

    def test_partition_filter(self):
        train, held = load_items(partition="train"), load_items(partition="eval")
        self.assertEqual(len(train) + len(held), len(self.items))
        self.assertFalse({i.id for i in train} & {i.id for i in held})
        with self.assertRaises(ValueError):
            load_items(partition="test")

    def test_prompts_carry_nothing_from_the_oracle(self):
        for item in self.items:
            with self.subTest(item=item.id):
                prompt = task_prompt(item, 4)
                self.assertIn(item.statement, prompt)
                self.assertNotIn(CANARY, prompt)
                self.assertNotIn(item.id, prompt)            # an item's own id is never part of a task
                self.assertNotIn("drop_", prompt)
                self.assertNotIn("without hypothesis", prompt)
                # the instructions name both verdicts once each; nothing else may
                self.assertEqual(prompt.count("verdict: proved"), 1)
                self.assertEqual(prompt.count("verdict: refuted"), 1)
                self.assertNotIn(CANARY, starter(item))

    def test_answer_keys_carry_the_canary_and_the_right_verdict(self):
        for item in self.items:
            with self.subTest(item=item.id):
                key = item.answer_key()
                self.assertTrue(key.startswith(f"-- verdict: {item.verdict}\n"))
                self.assertIn(CANARY, key)

    def test_statements_do_not_give_the_verdict_away_by_their_shape(self):
        # False twins are theorems minus a hypothesis, so shape and verdict are correlated. The
        # true statements without hypotheses are in the set to keep that from being a rule.
        bare = [i.verdict for i in self.items if hypotheses(i.statement) == 0]
        # (3 of 15 in 0.5.0: REVIEW.md item 3 records the skew)
        self.assertGreaterEqual(bare.count("proved"), 3, "every hypothesis-free statement would be false")
        # the best a solver can do by counting arrows: the majority verdict for each count
        by_count = defaultdict(Counter)
        for item in self.items:
            by_count[hypotheses(item.statement)][item.verdict] += 1
        best = sum(max(c.values()) for c in by_count.values()) / len(self.items)
        self.assertLessEqual(best, 0.70, f"counting arrows gets the verdict right {best:.0%} of the time")
        notation = [i.id for i in self.items if re.search(r"∃\s*\w+\s*∈", i.statement)]
        self.assertEqual(notation, [], "statements not written the way Lean prints them")

    def test_twin_prompts_differ_only_in_the_statement(self):
        for item in self.items:
            if not item.twin:
                continue
            twin = self.by_id[item.twin]
            a = task_prompt(item, 4).replace(item.statement, "<statement>")
            b = task_prompt(twin, 4).replace(twin.statement, "<statement>")
            self.assertEqual(a, b, item.id)


if __name__ == "__main__":
    unittest.main()

"""tools/spread.py: the arithmetic behind "is there anything here to learn from". No Lean."""
import json, os, sys, tempfile, unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
import spread


def rollouts(item, rewards, partition="train", family=None, codes=None):
    return [{"item": item, "family": family or item, "partition": partition, "reward": r,
             "errored": False, "timeout": False,
             "code": (codes[i] if codes else ("PASS" if r == 1 else "F10"))}
            for i, r in enumerate(rewards)]


class Spread(unittest.TestCase):
    def test_spread_share(self):
        self.assertEqual(spread.spread_share([0] * 8, 8), 0)            # a dead prompt
        self.assertEqual(spread.spread_share([1] * 8, 4), 0)            # a saturated one
        self.assertEqual(spread.spread_share([1] + [0] * 7, 8), 1)      # the whole group: one pass
        self.assertAlmostEqual(spread.spread_share([1] + [0] * 7, 4), 0.5)   # the pass is in half the fours
        self.assertIsNone(spread.spread_share([1, 0], 4))               # too few rollouts to say
        self.assertAlmostEqual(spread.spread_share([0.0, 0.5, 0.5], 2), 2 / 3)     # any reward, not only 0/1

    def test_an_average_hides_dead_items(self):
        # 2 of 8 items pass every time: a 25% pass rate, and not one group with anything to compare
        rows = [r for i in range(8) for r in rollouts(f"i{i}", [1.0 if i < 2 else 0.0] * 8)]
        lines = []
        spread.describe(rows, sizes=(8,), out=lines.append)
        text = "\n".join(lines)
        self.assertIn("mean reward 0.250", text)
        self.assertIn("never passed 6, always passed 2, mixed 0", text)
        self.assertIn("0.0% of groups", text)
        self.assertIn("it would be 90.0%", text)    # 1 - 0.25^8 - 0.75^8

    def test_errored_rollouts_are_left_out(self):
        rows = rollouts("a", [1.0, 0.0])
        rows.append({**rows[0], "errored": True, "reward": 0.0})
        lines = []
        spread.describe(rows, sizes=(2,), out=lines.append)
        self.assertIn("2 scored rollouts on 1 items (2 to 2 an item; 1 errored and left out)", lines[0])

    def test_rewarded_failures(self):
        # pass/fail: a failure can't beat its item's mean
        self.assertEqual(spread.rewarded_failures(spread.by_item(rollouts("a", [1.0, 0.0, 0.0]))), (0, 2))
        # partial credit: one failing answer scores above the mean of its group
        shaped = rollouts("a", [1.0, 0.6, 0.0, 0.0], codes=["PASS", "F10", "F10", "F10"])
        self.assertEqual(spread.rewarded_failures(spread.by_item(shaped)), (1, 3))
        # items with no pass, or no failure, are not counted
        self.assertEqual(spread.rewarded_failures(spread.by_item(rollouts("a", [0.0, 0.0]))), (0, 0))

    def test_sign_test(self):
        self.assertEqual(spread.sign_test(0, 0), 1.0)
        self.assertAlmostEqual(spread.sign_test(5, 0), 2 / 32)
        self.assertEqual(spread.sign_test(3, 3), 1.0)

    def test_a_pooled_gain_that_is_not_a_gain(self):
        # The later run has more rollouts on the easy item, so its pooled mean is higher, and
        # yet no item does better than it did.
        base = rollouts("easy", [1.0] * 2, "eval") + rollouts("hard", [0.0] * 8, "eval")
        later = rollouts("easy", [1.0] * 8, "eval") + rollouts("hard", [0.0] * 2, "eval")
        pooled = lambda rows: sum(r["reward"] for r in rows) / len(rows)
        self.assertGreater(pooled(later), pooled(base))
        lines = []
        spread.compare(later, base, out=lines.append)
        text = "\n".join(lines)
        self.assertIn("per-item change    +0.000", text)
        self.assertIn("0 better, 0 worse, 2 the same", text)

    def test_reads_both_file_shapes(self):
        with tempfile.TemporaryDirectory() as tmp:
            flat = os.path.join(tmp, "flat.jsonl")
            with open(flat, "w") as f:
                f.write(json.dumps({"item": "a", "reward": 1.0, "code": "PASS"}) + "\n")
            os.mkdir(os.path.join(tmp, "run"))
            trace = {"task": {"data": {"item": "b", "family": "fam", "partition": "eval"}},
                     "info": {"fab": {"code": "F13", "checker_code": "F13"}}, "errors": [],
                     "reward": 0.0, "is_timeout": False}
            with open(os.path.join(tmp, "run", "traces.jsonl"), "w") as f:
                f.write(json.dumps({"traces": [trace]}) + "\n")
            rows = spread.load([flat, os.path.join(tmp, "run")])
        self.assertEqual([(r["item"], r["partition"], r["timeout"]) for r in rows],
                         [("a", "train", False), ("b", "eval", True)])


if __name__ == "__main__":
    unittest.main()

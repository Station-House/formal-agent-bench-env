"""benchmark_format/ is what tools/benchmark_format.py writes, and tells an agent nothing.

No Lean here: `python3 tools/benchmark_format.py check --harness DIR` grades the items.
"""
import hashlib, json, os, re, sys, tomllib, unittest

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
import benchmark_format as bf
from formal_agent_bench.item import load_items

OUT = os.path.join(ROOT, "benchmark_format")
SHOWN = ("system.md", "properties.md", "policy.toml")  # and the spec: what an agent may see


def read(*parts):
    with open(os.path.join(OUT, *parts), encoding="utf-8") as f:
        return f.read()


class BenchmarkFormat(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.items = {i.id: i for i in load_items()}
        cls.index = json.loads(read("index.json"))

    def test_directory_is_up_to_date(self):
        self.assertEqual(bf.stale(OUT), [], "run: python3 tools/benchmark_format.py generate")

    def test_every_item_is_there_once(self):
        self.assertEqual(sorted(r["source_item"] for r in self.index), sorted(self.items))
        self.assertEqual(len({r["id"] for r in self.index}), len(self.items))
        self.assertEqual(len({r["module"] for r in self.index}), len(self.items))

    def test_layout_and_pins(self):
        for r in self.index:
            with self.subTest(item=r["id"]):
                old = self.items[r["source_item"]]
                item = tomllib.loads(read("items", r["id"], "item.toml"))
                policy = tomllib.loads(read("items", r["id"], "policy.toml"))
                spec = read("items", r["id"], "spec", r["module"] + ".lean")
                self.assertEqual(item["id"], r["id"])
                self.assertEqual(item["lean"], {"module": r["module"], "target": r["module"] + ".Target"})
                self.assertEqual(policy["pins"]["spec_sha256"], hashlib.sha256(spec.encode()).hexdigest())
                self.assertEqual(read("items", r["id"], "oracle", "verdict").strip(), r["verdict"])
                self.assertEqual(r["verdict"], bf.VERDICT[old.verdict])
                self.assertEqual(item["planted_bug"], old.verdict == "refuted")
                self.assertEqual(os.path.isdir(os.path.join(OUT, "items", r["id"], "oracle", "witness")),
                                 old.verdict == "refuted")
                # the definitions and the statement are the package's, character for character
                self.assertIn(old.spec_source(), spec)
                self.assertTrue(spec.endswith(f"def {r['module']}.Target : Prop :=\n  {old.statement}\n"))

    def test_answer_keys_are_in_submission_form(self):
        for r in self.index:
            with self.subTest(item=r["id"]):
                key = read("items", r["id"], "oracle", "answer_key", "Answer.lean")
                name = "solution" if r["verdict"] == "HOLDS" else "refutation"
                other = "refutation" if name == "solution" else "solution"
                self.assertIn(f"import {r['module']}\n", key)
                self.assertRegex(key, rf"namespace Submission\ntheorem {name} : .*{r['module']}\.Target := ")
                self.assertNotRegex(key, rf"theorem {other}\b")
                self.assertNotIn("-- verdict:", key)
                self.assertNotIn("FormalAgentBench.pinned", key)

    def test_what_an_agent_sees_does_not_say_the_verdict(self):
        # Per item, everything shown is the same text for a true item and a false one, apart
        # from the id, the module name, the spec's hash and the statement itself.
        shapes = set()
        for r in self.index:
            old = self.items[r["source_item"]]
            shown = [read("items", r["id"], f) for f in SHOWN]
            shown.append(read("items", r["id"], "spec", r["module"] + ".lean"))
            text = "\n".join(shown)
            for tell in (old.id, old.family.split("/")[1], "planted", "twin", "without its hypothesis",
                         "HOLDS", "VIOLATED", "refutes"):
                self.assertNotIn(tell, text.replace(old.spec_source(), "").replace(old.statement, ""),
                                 f"{r['id']}: `{tell}`")
            text = text.replace(old.statement, "<statement>").replace(r["id"], "<id>")
            text = text.replace(r["module"], "<mod>").replace(r["id"][3:], "<hash>")
            text = re.sub(r'spec_sha256 = "[0-9a-f]{64}"', "spec_sha256 = <sha>", text)
            shapes.add((old.spec_source(), text))
        self.assertEqual(len({t for _, t in shapes}), len({s for s, _ in shapes}),
                         "the shown text varies between items of one spec")

    def test_ids_do_not_sort_true_items_first(self):
        # ids are hashes, so their order carries nothing; a numbering in the old ids' order would
        # put every true item just before its false twins
        by_id = [r["verdict"] for r in sorted(self.index, key=lambda r: r["id"])]
        by_old = [r["verdict"] for r in sorted(self.index, key=lambda r: r["source_item"])]
        self.assertNotEqual(by_id, by_old)


if __name__ == "__main__":
    unittest.main()

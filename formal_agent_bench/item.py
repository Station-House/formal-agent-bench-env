import hashlib, os, re, tomllib

from .grade import STANDARD_AXIOMS

VERDICTS = ("proved", "refuted")
PARTITIONS = ("train", "eval")
# The package ships two item sets, each in a folder of its own:
#   rl_items/       the items generated from the weighted-quantile library in source/WQ
#                   (tools/make_items.py), partitions `train` and `eval`: what the environment
#                   trains and reports on
#   preview_items/  the FormalAgentBench harness's public preview items (tools/preview_items.py),
#                   partition `preview`: served in place of the others, only when asked for.
#                   They are public and few, so they are neither trained on by default nor
#                   counted with the `eval` items.
ITEMS_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "rl_items")
PREVIEW = "preview"
PREVIEW_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "preview_items")
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*\Z")


def hypotheses(statement):
    """How many hypotheses a statement has, as a solver could count them without proving
    anything: the `→` outside any brackets (so not the one in `(ok : Nat → Bool)`), up to the
    conclusion's first top-level `↔`, `∧`, `∨` or `∃`."""
    depth, count = 0, 0
    for ch in statement:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and ch == "→":
            count += 1
        elif depth == 0 and ch in "↔∧∨∃":
            break
    return count


class ItemError(Exception):
    """The item on disk is malformed or doesn't match its pinned hashes."""


def _sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def _read(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except (OSError, UnicodeDecodeError) as e:
        raise ItemError(f"{path}: {e}") from None


def _field(pol, key, typ):
    v = pol.get(key)
    # exact type: bool is an int, and a string is truthy, so neither may stand in for the other
    if type(v) is not typ:
        raise ItemError(f"policy.toml: `{key}` must be a {typ.__name__}, got {type(v).__name__}")
    return v


def _names(pol, key, default=None):
    v = pol.get(key, default)
    if type(v) is not list or any(type(x) is not str or not _NAME.match(x) for x in v):
        raise ItemError(f"policy.toml: `{key}` must be a list of Lean names")
    return tuple(v)


class Item:
    """One FormalAgentBench item in the SPEC §18.5 layout, loaded and checked against policy.toml."""

    def __init__(self, path):
        self.path = os.path.abspath(path)
        try:
            with open(os.path.join(self.path, "policy.toml"), "rb") as f:
                pol = tomllib.load(f)
        except (OSError, tomllib.TOMLDecodeError) as e:
            raise ItemError(f"{self.path}/policy.toml: {e}") from None

        defs_rel = _field(pol, "defs", str)
        if os.path.isabs(defs_rel) or ".." in defs_rel.split("/"):
            raise ItemError("policy.toml: `defs` must be a path inside the item")
        self.defs = _read(os.path.join(self.path, defs_rel))
        if _sha(self.defs) != _field(pol, "defs_sha256", str):
            raise ItemError(f"{self.path}: spec doesn't match defs_sha256 ({_sha(self.defs)})")

        self.statement = _field(pol, "statement", str).strip()
        if not self.statement:
            raise ItemError("policy.toml: `statement` is empty")
        if _sha(self.statement) != _field(pol, "statement_sha256", str):
            raise ItemError(f"{self.path}: statement doesn't match statement_sha256 "
                            f"({_sha(self.statement)})")

        self.opens = _names(pol, "open", [])
        self.axiom_whitelist = frozenset(_names(pol, "axiom_whitelist", list(STANDARD_AXIOMS)))
        self.checker = _field(pol, "checker", str)
        self.cpu_seconds = _field(pol, "check_cpu_seconds", int)
        if not 1 <= self.cpu_seconds <= 3600:
            raise ItemError("policy.toml: `check_cpu_seconds` must be between 1 and 3600")
        # The grade that counts gets twice the budget the agent is told about and checked against
        # while it works. A CPU limit can't be met exactly the same way twice, so a file that
        # just fits must not be failed by the difference between two runs.
        self.graded_cpu_seconds = 2 * self.cpu_seconds

        self.verdict = _read(os.path.join(self.path, "oracle", "verdict")).strip()
        if self.verdict not in VERDICTS:
            raise ItemError(f"{self.path}: oracle/verdict must be one of {VERDICTS}")

        self.id = os.path.basename(self.path)
        # Anything an agent might see carries this opaque id rather than the item's own, so that
        # no naming scheme for items can ever say what an item is.
        self.public_id = "task-" + _sha(self.id)[:10]
        system = os.path.join(self.path, "system.md")
        self.system = _read(system).strip() if os.path.exists(system) else ""

        # item.toml is metadata about the item, not part of what is graded. `family` groups the
        # items made from one theorem (a true item and its false twins): they share a partition,
        # and results should be clustered by it.
        meta = {}
        if os.path.exists(os.path.join(self.path, "item.toml")):
            try:
                with open(os.path.join(self.path, "item.toml"), "rb") as f:
                    meta = tomllib.load(f)
            except (OSError, tomllib.TOMLDecodeError) as e:
                raise ItemError(f"{self.path}/item.toml: {e}") from None
        self.partition = meta.get("partition", "train")
        if self.partition not in (*PARTITIONS, PREVIEW):
            raise ItemError(f"{self.path}/item.toml: `partition` must be one of {(*PARTITIONS, PREVIEW)}")
        self.family = meta.get("family", self.id)
        self.difficulty = meta.get("difficulty", "")
        self.twin = meta.get("twin", "")
        self.title = meta.get("title", "")
        if any(type(v) is not str for v in (self.family, self.difficulty, self.twin, self.title)):
            raise ItemError(f"{self.path}/item.toml: `family`, `difficulty`, `twin` and `title` must be strings")
        # The family names the theorem an item was made from, and a statement compared with that
        # name can give its verdict away, so task data carries this instead.
        self.public_family = "fam-" + _sha(self.family)[:10]

    def spec_source(self):
        return self.defs if self.defs.endswith("\n") else self.defs + "\n"

    def pinned_source(self):
        opens = f"open {' '.join(self.opens)} in\n" if self.opens else ""
        return (f"import Spec\nset_option autoImplicit false\n"
                f"{opens}def FormalAgentBench.pinned : Prop :=\n  {self.statement}\n"
                f"def FormalAgentBench.pinnedNeg : Prop := ¬ FormalAgentBench.pinned\n")

    def answer_key(self):
        """The reference answer. For tests and item checks only: never shown in an episode."""
        return _read(os.path.join(self.path, "oracle", "answer_key", "Answer.lean"))


def reference_pair(items):
    """`median_box` and the false twin that ships with it: the pair the tests and `tools/e2e.py`
    grade by hand."""
    med = next(i for i in items if i.title == "median_box")
    return med, next(i for i in items if i.id == med.twin)


def load_items(root=None, partition="all"):
    """Every item under `root`, in id order. `partition` keeps only the `train`, the `eval`
    or the `preview` items.

    Without a `root` these are the items shipped in this package: the generated items for `all`,
    `train` and `eval`, and the preview items, which live in a directory of their own, only
    for `preview`. So `all` is the generated set, as it was before there was a preview set."""
    if partition not in ("all", *PARTITIONS, PREVIEW):
        raise ValueError(f"partition must be `all` or one of {(*PARTITIONS, PREVIEW)}")
    root = root or (PREVIEW_DIR if partition == PREVIEW else ITEMS_DIR)
    items = [Item(os.path.join(root, d)) for d in sorted(os.listdir(root))
             if os.path.isfile(os.path.join(root, d, "policy.toml"))]
    return [item for item in items if partition in ("all", item.partition)]

"""FormalAgentBench: formal-verification questions with machine-checked answers, as an RL environment."""

__all__ = ["FormalAgentBenchTaskset"]


def __getattr__(name):
    # The grader and the item loader work without verifiers installed; the taskset needs it.
    if name == "FormalAgentBenchTaskset":
        from .taskset import FormalAgentBenchTaskset

        return FormalAgentBenchTaskset
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")

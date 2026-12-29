"""Answer pools and the answer distributions they define.

All generations of one model for one problem form a pool. Drawing from a
pool with replacement is an exact IID oracle for its label frequencies,
so every cost, target and bound of Appendix F refers to these
frequencies.
"""

import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

import numpy as np

POWERS = (2, 3, 4, 5)
INPUTS = ("7B, MATH500", "7B, AIME", "1.5B, MATH500")
CONCENTRATIONS = ("diffuse", "intermediate", "concentrated")
BOOTSTRAP_REPLICATES = 2000


@dataclass
class Pool:
    """The label frequencies of one model on one problem."""

    model: str
    benchmark: str
    problem: int
    generations: int
    p: np.ndarray

    @property
    def name(self) -> str:
        """Return a unique name."""
        return f"{self.model}-{self.benchmark}-{self.problem}"

    @property
    def spec(self) -> dict:
        """Return the specification of the pool as a simulated source."""
        return {"kind": "finite", "p": self.p, "name": self.name}

    @property
    def inputs(self) -> str:
        """Return the model and data set as written in the paper."""
        data = "MATH500" if self.benchmark == "math500" else "AIME"
        return f"{self.model.upper()}, {data}"

    @property
    def concentration(self) -> str:
        """Group the problem by the frequency of its commonest label."""
        largest = self.p.max()
        if largest < 0.3:
            return "diffuse"
        return "intermediate" if largest <= 0.7 else "concentrated"


def load_pools(directory: Path) -> list[Pool]:
    """Read all generations and return the pools in a fixed order."""
    labels = defaultdict(Counter)
    for path in sorted(directory.glob("*.jsonl")):
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                row = json.loads(line)
                key = row["model"], row["benchmark"], row["problem"]
                labels[key][row["label"]] += 1
    if not labels:
        raise FileNotFoundError(f"No generations in {directory}")
    pools = []
    for key in sorted(labels):
        counts = np.array([labels[key][x] for x in sorted(labels[key])])
        total = int(counts.sum())
        pools.append(Pool(*key, total, counts / total))
    return pools


def bootstrap_interval(values, statistic=np.mean) -> tuple[float, float]:
    """Return a 95% percentile interval from resampled problems."""
    values = np.asarray(values, dtype=float)
    rng = np.random.default_rng(0)
    size = (BOOTSTRAP_REPLICATES, len(values))
    replicates = statistic(values[rng.integers(len(values), size=size)], 1)
    low, high = np.quantile(replicates, [0.025, 0.975])
    return float(low), float(high)

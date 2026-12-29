"""An exact hybrid of Collision-map CFTP and early-abort rejection.

The hybrid produces outputs in groups of 32, the first by Collision-map
CFTP. After each group it compares both costs under the empirical
distribution of all samples consumed so far and uses the cheaper sampler
for the next group. The cost of rejection comes from its formula, that
of CFTP from 32 simulated outputs. The choice depends on past samples
only and the next group starts on fresh ones, so every output is exact.

The program divides the hybrid's cost by that of the cheaper fixed
sampler on every answer distribution and averages these ratios. It then
applies the tests of synthetic/exactness.py to a million hybrid outputs
in each of the 16 settings of Appendix E.
"""

import argparse
import concurrent.futures
import csv
import os
from collections import Counter
from pathlib import Path

import numpy as np

from answers.costs import column
from answers.pools import (
    INPUTS,
    POWERS,
    Pool,
    bootstrap_interval,
    load_pools,
)
from synthetic.exactness import SOURCES, TESTS, binned, holm, law_tests
from synthetic.sampler import (
    Distribution,
    derive_seed,
    replay,
    run_rejection,
    run_sampler,
)

SEED = 1
GROUP = 32
OUTPUTS = 1000
TEST_OUTPUTS = 1_000_000


def run_hybrid(source: Distribution, k: int, outputs: int, *seed) -> tuple:
    """Return the labels and sample counts of consecutive outputs."""
    state = derive_seed(*seed, "samples")
    simulation = derive_seed(*seed, "simulation")
    seen = Counter()
    labels, costs = [], []
    rejection = False
    for start in range(0, outputs, GROUP):
        count = min(GROUP, outputs - start)
        request = (*source.kernel_args(), k, count, state)
        if rejection:
            y, used, following = run_rejection(*request)
        else:
            y, used, _, following = run_sampler(*request, False)
        labels.append(y)
        costs.append(used)
        read = replay(*source.kernel_args(), int(used.sum()), state)
        seen.update(read.tolist())
        state = np.uint64(following)

        counts = np.array(list(seen.values()), dtype=float)
        empirical = Distribution(
            {"kind": "finite", "p": counts, "name": "empirical"}
        )
        _, simulated, _, simulation = run_sampler(
            *empirical.kernel_args(), k, GROUP, np.uint64(simulation), False
        )
        rejection = empirical.rejection_cost(k) < simulated.mean()
    return np.concatenate(labels), np.concatenate(costs)


def compare(task: tuple[Pool, int]) -> dict:
    """Measure the hybrid against the cheaper of the two samplers."""
    pool, k = task
    source = Distribution(pool.spec)
    _, hybrid = run_hybrid(source, k, OUTPUTS, SEED, "hybrid", pool.name, k)
    seed = derive_seed(SEED, "fixed", pool.name, k)
    _, cftp, _, _ = run_sampler(*source.kernel_args(), k, OUTPUTS, seed, False)
    rejection = source.rejection_cost(k)
    return {
        "inputs": pool.inputs,
        "benchmark": pool.benchmark,
        "problem": pool.problem,
        "k": k,
        "hybrid": float(hybrid.mean()),
        "cftp": float(cftp.mean()),
        "rejection": rejection,
        "ratio": float(hybrid.mean() / min(cftp.mean(), rejection)),
    }


def test_law(task: tuple[dict, int]) -> dict:
    """Test the output law of the hybrid in one setting."""
    spec, k = task
    source = Distribution(spec)
    name = (SEED, "law", source.name, k)
    labels, _ = run_hybrid(source, k, TEST_OUTPUTS, *name)
    y, q = binned(source, k, labels)
    rng = np.random.default_rng(derive_seed(*name, "noise"))
    tests = law_tests(y, q, rng)
    return {"distribution": source.name, "k": k, **tests}


def write(path: Path, rows: list[dict]) -> None:
    """Write rows to a CSV file."""
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    """Run both parts, write their rows and summarize."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--pools", type=Path, default=Path("generated/answers/pools")
    )
    parser.add_argument(
        "--output", type=Path, default=Path("generated/answers")
    )
    parser.add_argument("--workers", type=int, default=os.cpu_count())
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    tasks = [(pool, k) for pool in load_pools(args.pools) for k in POWERS]
    settings = [(spec, k) for spec in SOURCES for k in POWERS]
    with concurrent.futures.ProcessPoolExecutor(args.workers) as executor:
        rows = list(executor.map(compare, tasks, chunksize=8))
        laws = list(executor.map(test_law, settings))
    adjusted = holm([row[test] for row in laws for test in TESTS])
    write(args.output / "hybrid.csv", rows)
    write(args.output / "hybrid_exactness.csv", laws)

    print("\nHybrid cost / cost of the cheaper fixed sampler, mean ratio")
    for k in POWERS:
        ratios = column(rows, "ratio", k)
        low, high = bootstrap_interval(ratios)
        print(
            f"k={k}: {ratios.mean():.3f}, 95% interval over "
            f"{len(ratios)} problems [{low:.3f}, {high:.3f}]"
        )
    print("\nMean generations per exact output of the hybrid at k=4")
    for inputs in INPUTS:
        values = column(rows, "hybrid", 4, inputs=inputs)
        if len(values):
            print(f"{inputs}: {values.mean():.4g}")
    print(
        f"\nHolm-corrected rejections at level 0.05: "
        f"{sum(adjusted < 0.05)} of {len(adjusted)} tests."
    )


if __name__ == "__main__":
    main()

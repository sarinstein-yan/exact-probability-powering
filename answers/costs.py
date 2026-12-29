"""Measure the cost per exact output on every answer distribution.

For each pool and k = 2, ..., 5, Collision-map CFTP draws 10,000 outputs
from the pool's label frequencies. It stops earlier, but not before 200
outputs, once a million samples are used. The expected cost of
early-abort rejection and the lower bound mu_k of Theorem 2 are computed
from the frequencies. The program writes one CSV row per condition and
prints Table 3 and the values of Figure 3.
"""

import argparse
import concurrent.futures
import csv
import os
from pathlib import Path

import numpy as np

from answers.pools import (
    CONCENTRATIONS,
    INPUTS,
    POWERS,
    Pool,
    bootstrap_interval,
    load_pools,
)
from synthetic.sampler import Distribution, derive_seed, run_sampler

SEED = 1
TARGET_OUTPUTS = 10_000
FLOOR_OUTPUTS = 200
SAMPLE_BUDGET = 1_000_000
CHUNK = 200


def measure(task: tuple[Pool, int]) -> dict:
    """Run one condition and return its row."""
    pool, k = task
    source = Distribution(pool.spec)
    state = derive_seed(SEED, "costs", pool.name, k)
    costs = np.empty(0, dtype=np.int64)
    while len(costs) < TARGET_OUTPUTS and (
        len(costs) < FLOOR_OUTPUTS or costs.sum() < SAMPLE_BUDGET
    ):
        _, used, _, state = run_sampler(
            *source.kernel_args(), k, CHUNK, np.uint64(state), False
        )
        costs = np.r_[costs, used]
    # The output that exhausts the budget is the last one.
    last = int(np.searchsorted(np.cumsum(costs), SAMPLE_BUDGET))
    costs = costs[: max(FLOOR_OUTPUTS, last + 1)]
    mean = float(costs.mean())
    error = 1.96 * float(costs.std(ddof=1)) / np.sqrt(len(costs))
    mu, _ = source.mu(k)
    rejection = source.rejection_cost(k)
    return {
        "inputs": pool.inputs,
        "benchmark": pool.benchmark,
        "problem": pool.problem,
        "generations": pool.generations,
        "largest_frequency": float(pool.p.max()),
        "concentration": pool.concentration,
        "k": k,
        "outputs": len(costs),
        "cftp": mean,
        "cftp_ci_low": mean - error,
        "cftp_ci_high": mean + error,
        "rejection": rejection,
        "mu_k": mu,
        "cftp_price": mean / mu,
        "rejection_price": rejection / mu,
    }


def column(rows: list[dict], field: str, k: int, **match) -> np.ndarray:
    """Return one field of the rows with this k and matching entries."""
    return np.array(
        [
            row[field]
            for row in rows
            if row["k"] == k and all(row[f] == v for f, v in match.items())
        ]
    )


def print_costs(rows: list[dict]) -> None:
    """Print Table 3: CFTP / rejection, means over the problems."""
    print("\nMean generations per exact output, CFTP / rejection")
    print(" " * 34 + "".join(f"{f'k={k}':>20}" for k in POWERS))
    for inputs in INPUTS:
        for group in ("all", *CONCENTRATIONS):
            match = {"inputs": inputs}
            if group != "all":
                match["concentration"] = group
            cells, size = "", 0
            for k in POWERS:
                ours = column(rows, "cftp", k, **match)
                size = len(ours)
                if size:
                    rejection = column(rows, "rejection", k, **match)
                    cell = f"{ours.mean():.4g} / {rejection.mean():.4g}"
                    cells += f"{cell:>20}"
            if size:
                print(f"{inputs:15}{f'{group} ({size})':19}{cells}")
        for method in ("cftp", "rejection"):
            values = column(rows, method, 4, inputs=inputs)
            if len(values):
                low, high = bootstrap_interval(values)
                print(
                    f"{inputs:15}{method}, k=4: {values.mean():.4g}, "
                    f"95% interval over problems [{low:.4g}, {high:.4g}]"
                )


def print_prices(rows: list[dict]) -> None:
    """Print the price of exactness E[N] / mu_k on the median problem."""
    print("\nMedian E[N] / mu_k over the problems, and growth per unit of k")
    for inputs in INPUTS:
        for method in ("cftp", "rejection"):
            values = [
                column(rows, f"{method}_price", k, inputs=inputs)
                for k in POWERS
            ]
            if len(values[0]):
                medians = [float(np.median(v)) for v in values]
                slope = np.polyfit(POWERS, np.log(medians), 1)[0]
                cells = "".join(f"{m:8.3g}" for m in medians)
                print(f"{inputs:15}{method:10}{cells}   x{np.exp(slope):.2f}")


def main() -> None:
    """Run all conditions in parallel, write them and summarize."""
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
    with concurrent.futures.ProcessPoolExecutor(args.workers) as executor:
        rows = list(executor.map(measure, tasks, chunksize=8))
    with (args.output / "costs.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print_costs(rows)
    print_prices(rows)


if __name__ == "__main__":
    main()

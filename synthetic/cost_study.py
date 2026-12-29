"""Measure the cost of Collision-map CFTP on 39 source distributions.

For each distribution and power k, the program draws up to 10,000
outputs in checkpoints of 100. Every checkpoint has its own seed. After
the first 200 outputs, it stops once 50 million source draws have been
used, so expensive conditions keep fewer outputs. It reports E[N], the
mean number of source draws per output, and the ratio E[N] / mu_k,
where mu_k is the lower bound of Theorem 2. By Eq. 6, the ratio is also
E[T], the mean number of collision blocks per output.
"""

import argparse
import concurrent.futures
import csv
import json
import os
import statistics
import time
from pathlib import Path

import numpy as np

from synthetic.sampler import Distribution, derive_seed, run_sampler

SEED = 1
TARGET_OUTPUTS = 10_000
FLOOR_OUTPUTS = 200
DRAW_BUDGET = 50_000_000
CHECKPOINT = 100
FAMILIES = {
    "zipf": "Zipf, exponent 0.5-2",
    "heavy_head": "Heavy head: one label with 50-95% mass",
    "answer_like": "Answer-like: one or two frequent labels",
    "geometric": "Geometric, countably infinite",
    "dyadic": "Dyadic levels",
    "uniform": "Uniform",
}
FIELDS = [
    "distribution",
    "family",
    "k",
    "outputs",
    "total_draws",
    "total_maps",
    "budget_limited",
    "mean_draws",
    "mean_draws_ci_low",
    "mean_draws_ci_high",
    "mu_k",
    "mu_k_quadrature_error",
    "ratio",
    "ratio_ci_low",
    "ratio_ci_high",
    "mean_maps",
    "seconds_per_draw",
    "spec",
]


def distributions() -> list[dict]:
    """Return the 39 source distributions of the cost study."""
    specs = [
        {"kind": "uniform", "n": n, "name": f"U{n}"}
        for n in [2, 3, 4, 5, 8, 10, 16, 32, 64, 128, 256, 1024, 4096]
        + [65536, 1048576]
    ]
    specs += [
        {"kind": "zipf", "n": n, "s": s, "name": f"Zipf{n}s{s}"}
        for n in [64, 10000]
        for s in [0.5, 1, 1.5, 2]
    ]
    specs += [
        {"kind": "geometric", "mean": m, "name": f"Geom{m}"}
        for m in [2, 8, 64, 512]
    ]
    specs += [
        {"kind": "heavy_head", "h": h, "tail_n": n, "name": f"Head{h}tail{n}"}
        for h in [0.5, 0.8, 0.95]
        for n in [1000, 100000]
    ]
    specs += [
        {"kind": "dyadic", "levels": levels, "name": f"Dyadic{levels}"}
        for levels in [4, 8, 12]
    ]
    heads = [([0.8], 200), ([0.4, 0.2], 500), ([0.15], 5000)]
    specs += [
        {
            "kind": "answer_like",
            "head": head,
            "tail_n": n,
            "s": 1,
            "name": f"Answer{i}",
        }
        for i, (head, n) in enumerate(heads)
    ]
    return specs


def conditions() -> list[tuple[dict, int]]:
    """Return the 223 (distribution, k) pairs: k <= 8 on support <= 64."""
    tasks = []
    for spec in distributions():
        n = Distribution(spec).n
        largest = 8 if 0 < n <= 64 else 6
        tasks += [(spec, k) for k in range(2, largest + 1)]
    return tasks


def mean_ci(values: np.ndarray) -> tuple[float, float, float]:
    """Return the mean and its normal 95% confidence interval."""
    mean = float(values.mean())
    se = float(values.std(ddof=1) / np.sqrt(len(values)))
    return mean, mean - 1.96 * se, mean + 1.96 * se


def measure(task: tuple[dict, int]) -> dict:
    """Run one condition and return its summary row."""
    spec, k = task
    source = Distribution(spec)
    ident = f"{source.name}_k{k}"
    draws, maps = [], []
    used, seconds, chunk = 0, 0.0, 0
    while len(draws) < TARGET_OUTPUTS and (
        len(draws) < FLOOR_OUTPUTS or used < DRAW_BUDGET
    ):
        count = min(CHECKPOINT, TARGET_OUTPUTS - len(draws))
        seed = derive_seed(SEED, ident, chunk)
        start = time.perf_counter()
        _, n_draws, n_maps, _ = run_sampler(
            *source.kernel_args(), k, count, seed, False
        )
        seconds += time.perf_counter() - start
        draws.extend(n_draws)
        maps.extend(n_maps)
        used += int(n_draws.sum())
        chunk += 1
    draws = np.asarray(draws)
    maps = np.asarray(maps)
    mu, mu_error = source.mu(k)
    mean, low, high = mean_ci(draws)
    return {
        "distribution": source.name,
        "family": source.kind,
        "k": k,
        "outputs": len(draws),
        "total_draws": int(draws.sum()),
        "total_maps": int(maps.sum()),
        "budget_limited": len(draws) < TARGET_OUTPUTS,
        "mean_draws": mean,
        "mean_draws_ci_low": low,
        "mean_draws_ci_high": high,
        "mu_k": mu,
        "mu_k_quadrature_error": mu_error,
        "ratio": mean / mu,
        "ratio_ci_low": low / mu,
        "ratio_ci_high": high / mu,
        "mean_maps": float(maps.mean()),
        "seconds_per_draw": seconds / int(draws.sum()),
        "spec": json.dumps(spec, sort_keys=True),
    }


def family_medians(rows: list[dict]) -> list[tuple[str, list]]:
    """Return median E[N]/mu_k per family and for all non-uniform sources."""
    groups = [(label, [kind]) for kind, label in FAMILIES.items()]
    others = [kind for kind in FAMILIES if kind != "uniform"]
    groups.append(("All non-uniform (24 distributions)", others))
    table = []
    for label, kinds in groups:
        values = []
        for k in range(2, 9):
            ratios = [
                r["ratio"]
                for r in rows
                if r["family"] in kinds and int(r["k"]) == k
            ]
            values.append(
                (statistics.median(ratios), len(ratios)) if ratios else None
            )
        table.append((label, values))
    return table


def print_rejection(rows: list[dict]) -> None:
    """Compare E[N] with the expected cost of early-abort rejection."""
    ratios = {}
    for row in rows:
        source = Distribution(json.loads(row["spec"]))
        cost = source.rejection_cost(int(row["k"]))
        ratios[row["distribution"], int(row["k"])] = cost / row["mean_draws"]
    cheaper = sum(ratio < 1 for ratio in ratios.values())
    print(f"\nRejection has the lower cost in {cheaper} of {len(ratios)}.")
    print("Cost of rejection / cost of CFTP, smallest and largest")
    for k in range(2, 9):
        part = {name: r for (name, power), r in ratios.items() if power == k}
        low, high = min(part, key=part.get), max(part, key=part.get)
        print(f"k={k}: {part[low]:.3f} ({low}), {part[high]:.3g} ({high})")


def print_summary(rows: list[dict]) -> None:
    """Print the family medians and the largest ratios of Table 2."""
    header = "k".ljust(42) + "".join(f"{k:>8}" for k in range(2, 9))
    print("\nMedian E[N] / mu_k (number of distributions in brackets)")
    print(header)
    for label, values in family_medians(rows):
        cells = "".join(f"{v[0]:8.2f}" if v else f"{'-':>8}" for v in values)
        sizes = sorted({v[1] for v in values if v})
        print(f"{label} {sizes}".ljust(42) + cells)
    largest = [
        max(r["ratio"] for r in rows if int(r["k"]) == k) for k in range(2, 9)
    ]
    cells = "".join(f"{value:8.2f}" for value in largest)
    print("Largest of all distributions".ljust(42) + cells)
    print_rejection(rows)
    per_draw = statistics.median(r["seconds_per_draw"] for r in rows)
    print(
        f"\n{len(rows)} conditions, "
        f"{sum(r['outputs'] for r in rows):,} outputs, "
        f"{sum(r['total_draws'] for r in rows):,} source draws; "
        f"{sum(r['budget_limited'] for r in rows)} conditions stopped "
        "by the draw budget."
    )
    print(
        "Median time per source draw: "
        f"{per_draw * 1e6:.3f} microseconds (hardware-dependent)."
    )


def main() -> None:
    """Run all conditions in parallel and write one CSV row for each."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=os.cpu_count())
    parser.add_argument(
        "--output", type=Path, default=Path("generated/synthetic")
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    tasks = conditions()
    rows = []
    with concurrent.futures.ProcessPoolExecutor(args.workers) as pool:
        for row in pool.map(measure, tasks):
            rows.append(row)
            print(
                f"{len(rows):3}/{len(tasks)} {row['distribution']} "
                f"k={row['k']}: {row['outputs']} outputs, "
                f"E[N]/mu_k = {row['ratio']:.3f}",
                flush=True,
            )
    rows.sort(key=lambda r: (r["distribution"], r["k"]))
    with open(args.output / "cost_study.csv", "w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=FIELDS)
        writer.writeheader()
        writer.writerows(
            {f: repr_value(row[f]) for f in FIELDS} for row in rows
        )
    print_summary(rows)


def repr_value(value):
    """Write floats with full precision."""
    return repr(value) if isinstance(value, float) else value


if __name__ == "__main__":
    main()

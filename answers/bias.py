"""Measure the bias of two approximate samplers on answer distributions.

CALM's batch method draws a batch of samples and chooses a label from
its counts. Its output law is estimated by averaging, over 4,096 batches,
the conditional law of the choice given the batch. Batches of 16, 64 and
256 samples are nested. The first-collision shortcut returns the first
label that is seen k times; its law is estimated from 8,192 outputs. The
program prints the total-variation distances to q_k of Table 5, for the
MATH500 answers of the 7B model at k = 4.
"""

import argparse
import concurrent.futures
import csv
import os
from functools import partial
from pathlib import Path

import numpy as np

from answers.pools import Pool, load_pools
from synthetic.sampler import Distribution, derive_seed, run_sampler

SEED = 1
BATCHES = 4096
BATCH_SIZES = (16, 64, 256)
SHORTCUT_OUTPUTS = 8192
GROUPS = 16
SIGN_REPLICATES = 64


def batch_law(counts: np.ndarray, k: int) -> np.ndarray:
    """Return the law of the batch method's choice for rows of counts.

    A label seen c times has weight binom(c, j). Here j is k, or the
    largest count of the batch if no label is seen k times.
    """
    j = np.minimum(k, counts.max(axis=1, keepdims=True))
    weights = np.ones(counts.shape)
    for i in range(k):
        # The factor c - i completes c (c - 1) ... (c - j + 1); the
        # denominator j! is the same for all labels of a batch.
        weights *= np.where(i < j, np.maximum(counts - i, 0), 1)
    return weights / weights.sum(axis=1, keepdims=True)


def corrected_distance(laws: np.ndarray, q: np.ndarray, rng) -> float:
    """Return the TV distance of the mean law to q without its noise.

    The rows of ``laws`` are independent estimates of one law. The noise
    of their mean inflates the distance. The inflation is estimated by
    adding a second copy of the noise, namely the deviations of the rows
    with random signs, and subtracted.
    """
    groups = len(laws)
    mean = laws.mean(axis=0)
    deviations = (laws - mean) / np.sqrt(groups * (groups - 1))
    signs = rng.choice([-1.0, 1.0], size=(SIGN_REPLICATES, groups))
    distance = 0.5 * np.abs(mean - q).sum()
    noisy = 0.5 * np.abs(mean - q + signs @ deviations).sum(axis=1)
    return float(2 * distance - noisy.mean())


def measure(pool: Pool, k: int) -> list[dict]:
    """Return the cost and bias of every approximate sampler."""
    source = Distribution(pool.spec)
    q = source.target(k)
    rng = np.random.default_rng(derive_seed(SEED, "bias", pool.name, k))
    results = []
    counts, size = 0, 0
    for batch_size in BATCH_SIZES:
        added = rng.multinomial(batch_size - size, source.p, size=BATCHES)
        counts, size = counts + added, batch_size
        laws = batch_law(counts, k).reshape(GROUPS, -1, len(q)).mean(axis=1)
        bias = corrected_distance(laws, q, rng)
        results.append((f"batch of {batch_size}", batch_size, bias))
    seed = derive_seed(SEED, "shortcut", pool.name, k)
    labels, used, _, _ = run_sampler(
        *source.kernel_args(), k, SHORTCUT_OUTPUTS, seed, True
    )
    laws = np.array(
        [
            np.bincount(part, minlength=len(q)) / len(part)
            for part in np.split(labels, GROUPS)
        ]
    )
    bias = corrected_distance(laws, q, rng)
    results.append(("first collision", float(used.mean()), bias))
    return [
        {
            "problem": pool.problem,
            "concentration": pool.concentration,
            "k": k,
            "method": method,
            "generations": cost,
            "bias": bias,
        }
        for method, cost, bias in results
    ]


def main() -> None:
    """Run all problems in parallel, write their rows and summarize."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--pools", type=Path, default=Path("generated/answers/pools")
    )
    parser.add_argument(
        "--output", type=Path, default=Path("generated/answers")
    )
    parser.add_argument("--k", type=int, default=4)
    parser.add_argument("--workers", type=int, default=os.cpu_count())
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    pools = [p for p in load_pools(args.pools) if p.inputs == "7B, MATH500"]
    if not pools:
        raise SystemExit("Generate the MATH500 pools of the 7B model first.")
    with concurrent.futures.ProcessPoolExecutor(args.workers) as executor:
        parts = executor.map(partial(measure, k=args.k), pools, chunksize=4)
        rows = [row for part in parts for row in part]
    with (args.output / "bias.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    print(f"\nGenerations per output and bias at k={args.k}")
    for group in ("all", "diffuse"):
        selected = [r for r in rows if group in ("all", r["concentration"])]
        for method in dict.fromkeys(r["method"] for r in selected):
            part = [r for r in selected if r["method"] == method]
            cost = np.mean([r["generations"] for r in part])
            bias = np.mean([r["bias"] for r in part])
            print(
                f"{f'{group} ({len(part)})':14}{method:17}"
                f"{cost:8.4g}{bias:10.2g}"
            )


if __name__ == "__main__":
    main()

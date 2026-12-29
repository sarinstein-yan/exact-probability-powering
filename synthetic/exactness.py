"""Test the output law of Collision-map CFTP on 16 million outputs.

There are 16 cases: four sources (the paper's four-label law
(1/2, 1/4, 1/8, 1/8), uniform on 3 labels, Zipf with exponent 1 on 8
labels, and the countably infinite geometric law with mean 2), each with
k = 2, ..., 5. Each case is one uninterrupted stream of 1,000,000
consecutive outputs. It is generated in checkpoints of 10,000 outputs
that carry the generator state forward. Each case gets three tests,
48 in all, with a Holm correction across the 48:

- marginal: Pearson chi-square of the output counts against q_k;
- disjoint pairs: Pearson chi-square of the pairs (1st, 2nd),
  (3rd, 4th), ... against the product law q_k x q_k;
- adjacent pairs: the overlapping pairs (i, i + 1), calibrated by 999
  random permutations of the same outputs.

Cells with expected count below 5 are pooled. The geometric source is
never truncated; only its outputs are binned, with all labels >= 8 in
one cell. As a positive control, the marginal test is also applied to
1,000,000 outputs of the first-collision shortcut, which returns the
first label to appear k times. That shortcut is biased unless the source
is uniform, so it should be rejected in the 12 non-uniform cases.
"""

import argparse
import concurrent.futures
import csv
import os
from pathlib import Path

import numpy as np
from numba import njit
from scipy.stats import chisquare

from synthetic.sampler import (
    Distribution,
    _uniform01,
    derive_seed,
    run_sampler,
)

SEED = 1
CHECKPOINTS = 100
CHECKPOINT = 10_000
# The smallest possible p-value, 1 / 1000, is below 0.05 / 48, so the
# permutation test can reject after the Holm correction.
PERMUTATIONS = 999
NOISE_REPLICATES = 1000
GEOMETRIC_TAIL_BIN = 8
SOURCES = [
    {
        "kind": "finite",
        "p": [0.5, 0.25, 0.125, 0.125],
        "name": "paper_four_label",
    },
    {"kind": "uniform", "n": 3, "name": "U3"},
    {"kind": "zipf", "n": 8, "s": 1, "name": "Zipf8s1"},
    {"kind": "geometric", "mean": 2, "name": "Geometric2"},
]
FIELDS = [
    "distribution",
    "k",
    "outputs",
    "total_draws",
    "tv",
    "tv_noise_median",
    "tv_noise_low",
    "tv_noise_high",
    "marginal_p",
    "marginal_df",
    "disjoint_pair_p",
    "disjoint_pair_df",
    "adjacent_permutation_p",
    "marginal_p_holm48",
    "disjoint_pair_p_holm48",
    "adjacent_permutation_p_holm48",
    "first_collision_tv",
    "first_collision_p",
    "first_collision_p_holm16",
]
TESTS = ["marginal_p", "disjoint_pair_p", "adjacent_permutation_p"]


def pooled_chisquare(observed, expected) -> tuple[float, int]:
    """Return the Pearson p-value and degrees of freedom.

    Cells with expected count below 5 are pooled into one cell. If that
    cell is still below 5, it joins the smallest cell of at least 5.
    """
    o = np.asarray(observed).ravel()
    e = np.asarray(expected).ravel()
    groups, small = [], []
    for i in range(len(e)):
        if e[i] >= 5:
            groups.append([i])
        else:
            small.append(i)
    if small:
        if sum(e[i] for i in small) < 5 and groups:
            j = min(
                range(len(groups)), key=lambda j: sum(e[i] for i in groups[j])
            )
            groups[j] += small
        else:
            groups.append(small)
    oo = np.array([o[g].sum() for g in groups])
    ee = np.array([e[g].sum() for g in groups])
    ee *= oo.sum() / ee.sum()
    return float(chisquare(oo, ee).pvalue), len(ee) - 1


@njit(cache=True)
def permuted_pairs(labels, cells, permutations, seed):
    """Count the adjacent pairs in random permutations of the labels."""
    state = np.uint64(seed)
    labels = labels.astype(np.uint8)
    pairs = np.zeros((permutations, cells * cells), dtype=np.int64)
    for row in range(permutations):
        for i in range(len(labels) - 1, 0, -1):
            state, u = _uniform01(state)
            j = int(u * (i + 1))
            labels[i], labels[j] = labels[j], labels[i]
        for i in range(1, len(labels)):
            pairs[row, labels[i - 1] * cells + labels[i]] += 1
    return pairs


def permutation_test(y: np.ndarray, q: np.ndarray, rng) -> float:
    """Return the p-value of the overlapping pairs (i, i + 1)."""
    c = len(q)
    expected = ((len(y) - 1) * np.outer(q, q)).ravel()
    used = expected >= 5

    def statistic(pairs):
        deviations = pairs[..., used] - expected[used]
        return (deviations**2 / expected[used]).sum(axis=-1)

    actual = statistic(np.bincount(y[:-1] * c + y[1:], minlength=c * c))
    null = statistic(permuted_pairs(y, c, PERMUTATIONS, rng.integers(2**63)))
    return float((1 + (null >= actual).sum()) / (PERMUTATIONS + 1))


def holm(pvalues) -> np.ndarray:
    """Return Holm-adjusted p-values."""
    a = np.asarray(pvalues)
    adjusted = np.empty(len(a))
    running = 0.0
    for rank, i in enumerate(np.argsort(a)):
        running = max(running, min(1.0, (len(a) - rank) * a[i]))
        adjusted[i] = running
    return adjusted


def binned(source: Distribution, k: int, labels: np.ndarray) -> tuple:
    """Return the labels as cell numbers and q_k on these cells."""
    if source.kind == "geometric":
        q = source.target(k, GEOMETRIC_TAIL_BIN)
        return np.minimum(labels, GEOMETRIC_TAIL_BIN), q
    return labels, source.target(k)


def law_tests(y: np.ndarray, q: np.ndarray, rng) -> dict:
    """Compare consecutive outputs with independent draws from q."""
    c, n = len(q), len(y)
    counts = np.bincount(y, minlength=c)
    # TV distances of exact multinomial samples give the noise floor.
    noise = [
        0.5 * np.abs(rng.multinomial(n, q) / n - q).sum()
        for _ in range(NOISE_REPLICATES)
    ]
    disjoint = np.bincount(y[::2] * c + y[1::2], minlength=c * c)
    marginal_p, marginal_df = pooled_chisquare(counts, n * q)
    pair_p, pair_df = pooled_chisquare(disjoint, (n // 2) * np.outer(q, q))
    return {
        "outputs": n,
        "tv": float(0.5 * np.abs(counts / n - q).sum()),
        "tv_noise_median": float(np.median(noise)),
        "tv_noise_low": float(np.quantile(noise, 0.025)),
        "tv_noise_high": float(np.quantile(noise, 0.975)),
        "marginal_p": marginal_p,
        "marginal_df": marginal_df,
        "disjoint_pair_p": pair_p,
        "disjoint_pair_df": pair_df,
        "adjacent_permutation_p": permutation_test(y, q, rng),
    }


def test_case(task: tuple[dict, int]) -> dict:
    """Generate one case's outputs and return its test results."""
    spec, k = task
    source = Distribution(spec)
    ident = f"{source.name}_k{k}"
    state = derive_seed(SEED, ident, "continuous")
    first_state = derive_seed(SEED, ident, "first_continuous")
    outputs, firsts, draws = [], [], 0
    for _ in range(CHECKPOINTS):
        y, n_draws, _, state = run_sampler(
            *source.kernel_args(), k, CHECKPOINT, state, False
        )
        f, _, _, first_state = run_sampler(
            *source.kernel_args(), k, CHECKPOINT, first_state, True
        )
        # Numba returns the state as a Python int; keep it unsigned.
        state, first_state = np.uint64(state), np.uint64(first_state)
        outputs.append(y)
        firsts.append(f)
        draws += int(n_draws.sum())
    y, q = binned(source, k, np.concatenate(outputs))
    f, _ = binned(source, k, np.concatenate(firsts))
    rng = np.random.default_rng(derive_seed(SEED, ident, "noise"))
    first_counts = np.bincount(f, minlength=len(q))
    first_p, _ = pooled_chisquare(first_counts, len(f) * q)
    first_tv = 0.5 * np.abs(first_counts / len(f) - q).sum()
    return {
        "distribution": source.name,
        "k": k,
        "total_draws": draws,
        **law_tests(y, q, rng),
        "first_collision_tv": float(first_tv),
        "first_collision_p": first_p,
    }


def main() -> None:
    """Run the 16 cases in parallel, correct, write and summarize."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=os.cpu_count())
    parser.add_argument(
        "--output", type=Path, default=Path("generated/synthetic")
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    tasks = [(spec, k) for spec in SOURCES for k in range(2, 6)]
    with concurrent.futures.ProcessPoolExecutor(args.workers) as pool:
        rows = list(pool.map(test_case, tasks))
    adjusted = holm([row[t] for row in rows for t in TESTS])
    for j, row in enumerate(rows):
        for i, t in enumerate(TESTS):
            row[t + "_holm48"] = float(adjusted[3 * j + i])
    first = holm([row["first_collision_p"] for row in rows])
    for row, value in zip(rows, first):
        row["first_collision_p_holm16"] = float(value)
    with open(args.output / "exactness.csv", "w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=FIELDS)
        writer.writeheader()
        for row in rows:
            writer.writerow(
                {
                    f: repr(row[f]) if isinstance(row[f], float) else row[f]
                    for f in FIELDS
                }
            )
    print(
        f"{'case':16}{'TV':>10}{'TV noise 95%':>22}"
        f"{'marginal p':>12}{'disjoint p':>12}{'adjacent p':>12}"
        f"{'first-coll. TV':>16}"
    )
    for row in rows:
        noise = f"[{row['tv_noise_low']:.5f}, {row['tv_noise_high']:.5f}]"
        print(
            f"{row['distribution'] + ' k=' + str(row['k']):16}"
            f"{row['tv']:10.5f}{noise:>22}"
            f"{row['marginal_p']:12.3f}{row['disjoint_pair_p']:12.3f}"
            f"{row['adjacent_permutation_p']:12.3f}"
            f"{row['first_collision_tv']:16.4f}"
        )
    rejected = sum(row[t + "_holm48"] < 0.05 for row in rows for t in TESTS)
    controls = [row for row in rows if row["distribution"] != "U3"]
    caught = sum(row["first_collision_p_holm16"] < 0.05 for row in controls)
    print(
        f"\n{sum(row['outputs'] for row in rows):,} CFTP outputs. "
        f"Holm-corrected rejections at level 0.05: {rejected} of "
        f"{3 * len(rows)} tests.\nFirst-collision shortcut rejected in "
        f"{caught} of {len(controls)} non-uniform cases "
        "(Holm across 16; uniform U3 is a null control)."
    )


if __name__ == "__main__":
    main()

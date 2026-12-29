"""Compare the measured cost on uniform sources with its exact value.

On a uniform source, the number of distinct values that the composed map
takes is a Markov chain. The recursion of Appendix B.3 therefore gives
the mean number of blocks E[T], which equals E[N] / mu_k. The program
evaluates it for the uniform sources with at most 32 labels in the cost
study, prints it next to the measured value, and counts how many of the
95% confidence intervals contain it.
"""

import argparse
import concurrent.futures
import csv
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path


def multiply(a: list, b: list) -> list:
    """Return the coefficients of the product of two polynomials."""
    product = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return product


def block_label_law(n: int, k: int) -> list[float]:
    """Return P(D = d) for d = 0, ..., n distinct labels in a block."""
    counts = [Fraction(0)] + [Fraction(1, factorial(r)) for r in range(1, k)]
    law, power = [0.0], [Fraction(1)]
    for d in range(1, n + 1):
        orderings = sum(
            Fraction(factorial(k + s - 1), factorial(k - 1) * n ** (k + s)) * c
            for s, c in enumerate(power)
        )
        law.append(float(n * comb(n - 1, d - 1) * orderings))
        power = multiply(power, counts)
    return law


def collision_mean(n: int, k: int) -> float:
    """Return mu_k, the mean draws until a label has appeared k times."""
    counts = [Fraction(1, factorial(r)) for r in range(k)]
    power = [Fraction(1)]
    for _ in range(n):
        power = multiply(power, counts)
    return float(
        sum(Fraction(factorial(j), n**j) * c for j, c in enumerate(power))
    )


def mean_blocks(n: int, k: int) -> float:
    """Return E[T] for the uniform source on n labels."""
    law = block_label_law(n, k)
    remaining = [0.0] * (n + 1)
    for m in range(2, n + 1):
        moves = [0.0] * (n + 1)
        for d in range(1, n + 1):
            # n - d + 1 labels map to the winner. If r of the current m
            # values are among them, these r values merge into one.
            size = n - d + 1
            for r in range(max(0, size - (n - m)), min(m, size) + 1):
                ways = comb(m, r) * comb(n - m, size - r)
                chance = ways / comb(n, size)
                moves[m - max(r - 1, 0)] += law[d] * chance
        later = sum(p * e for p, e in zip(moves[:m], remaining))
        remaining[m] = (1 + later) / (1 - moves[m])
    return 1 + sum(p * e for p, e in zip(law, remaining))


def main() -> None:
    """Evaluate the recursion for all small uniform sources."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--costs",
        type=Path,
        default=Path(__file__).resolve().parent / "reference/cost_study.csv",
    )
    args = parser.parse_args()
    with args.costs.open(newline="") as stream:
        rows = [r for r in csv.DictReader(stream) if r["family"] == "uniform"]
    measured = {
        (json.loads(row["spec"])["n"], int(row["k"])): row for row in rows
    }
    cells = sorted(cell for cell in measured if cell[0] <= 32)
    with concurrent.futures.ProcessPoolExecutor() as pool:
        means = list(pool.map(collision_mean, *zip(*cells)))
        blocks = list(pool.map(mean_blocks, *zip(*cells)))
    inside = 0
    print("  n  k     mu_k      E[T]  measured E[N]/mu_k [95% interval]")
    for (n, k), mu, exact in zip(cells, means, blocks):
        row = measured[n, k]
        low, high = float(row["ratio_ci_low"]), float(row["ratio_ci_high"])
        inside += low <= exact <= high
        print(
            f"{n:3}{k:3}{mu:9.4f}{exact:10.4f}"
            f"{float(row['ratio']):10.4f} [{low:.4f}, {high:.4f}]"
        )
    print(f"{inside} of {len(cells)} intervals contain the exact value.")


if __name__ == "__main__":
    main()

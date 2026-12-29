"""Compare fresh synthetic results with the shipped reference records."""

import argparse
import csv
import json
import math
from pathlib import Path

from synthetic.exactness import TESTS, holm

# Timing depends on the hardware and is never compared.
SKIP = {"seconds_per_draw"}


def read(path: Path) -> dict:
    """Return the rows of a CSV file keyed by distribution and k."""
    with path.open(newline="") as stream:
        return {(r["distribution"], r["k"]): r for r in csv.DictReader(stream)}


def compare(name: str, generated: Path, reference: Path) -> list[dict]:
    """Check every record; floats to a relative 1e-12, others exactly."""
    actual = read(generated / name)
    expected = read(reference / name)
    if actual.keys() != expected.keys():
        raise ValueError(f"{name}: the set of conditions differs")
    exact = 0
    for key, row in expected.items():
        for field, value in row.items():
            if field in SKIP:
                continue
            fresh = actual[key][field]
            if fresh == value:
                exact += 1
                continue
            try:
                close = math.isclose(float(fresh), float(value), rel_tol=1e-12)
            except ValueError:
                close = False
            if not close:
                raise ValueError(f"{name}: {key} {field}: {fresh} != {value}")
    print(f"{name}: {len(expected)} conditions match ({exact} fields exact).")
    return list(actual.values())


def check_cost_study(rows: list[dict]) -> None:
    """Recompute the cost identities from the integer totals."""
    for row in rows:
        outputs = int(row["outputs"])
        if not 200 <= outputs <= 10_000:
            raise ValueError("Output count outside the stopping rule")
        mean = int(row["total_draws"]) / outputs
        if not math.isclose(mean, float(row["mean_draws"]), rel_tol=1e-12):
            raise ValueError("Mean draws differ from the total")
        ratio = float(row["mean_draws"]) / float(row["mu_k"])
        if not math.isclose(ratio, float(row["ratio"]), rel_tol=1e-12):
            raise ValueError("E[N]/mu_k differs from its parts")
        spec = json.loads(row["spec"])
        if spec["name"] != row["distribution"]:
            raise ValueError("Specification does not match its name")
    if len(rows) != 223 or len({r["distribution"] for r in rows}) != 39:
        raise ValueError("Expected 39 distributions and 223 conditions")


def check_exactness(rows: list[dict]) -> None:
    """Recompute the Holm corrections and the rejection counts."""
    pvalues = [float(row[t]) for row in rows for t in TESTS]
    adjusted = holm(pvalues)
    stored = [float(row[t + "_holm48"]) for row in rows for t in TESTS]
    if any(not math.isclose(a, b) for a, b in zip(adjusted, stored)):
        raise ValueError("Holm-adjusted p-values are inconsistent")
    if sum(int(row["outputs"]) for row in rows) != 16_000_000:
        raise ValueError("Expected 16,000,000 CFTP outputs")
    rejected = sum(a < 0.05 for a in adjusted)
    controls = [row for row in rows if row["distribution"] != "U3"]
    caught = sum(float(r["first_collision_p_holm16"]) < 0.05 for r in controls)
    print(
        f"Exactness: {rejected} of {len(pvalues)} Holm-corrected tests "
        f"reject; the first-collision shortcut is rejected in {caught} of "
        f"{len(controls)} non-uniform cases."
    )


def main() -> None:
    """Locate the generated and reference directories."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--generated", type=Path, default=Path("generated/synthetic")
    )
    parser.add_argument(
        "--reference",
        type=Path,
        default=Path(__file__).resolve().parent / "reference",
    )
    parser.add_argument(
        "--only",
        choices=["cost_study", "exactness"],
        help="check one of the two programs only",
    )
    args = parser.parse_args()
    if args.only != "exactness":
        rows = compare("cost_study.csv", args.generated, args.reference)
        check_cost_study(rows)
    if args.only != "cost_study":
        rows = compare("exactness.csv", args.generated, args.reference)
        check_exactness(rows)
    print("PASS: all compared records match the reference.")


if __name__ == "__main__":
    main()

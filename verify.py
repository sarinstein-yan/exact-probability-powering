"""Compare freshly generated numerical data with the manuscript reference."""

import argparse
import csv
import json
import math
import statistics
from collections import defaultdict
from pathlib import Path


def verify(generated: Path, reference: Path) -> None:
    """Check exact records, independently recomputed means, and counts."""
    actual = json.loads((generated / "summary.json").read_text())
    expected = json.loads((reference / "summary.json").read_text())
    if actual != expected:
        raise ValueError("Generated summary differs from the reference")
    name = "uniform_requests.csv"
    if (generated / name).read_bytes() != (reference / name).read_bytes():
        raise ValueError("Uniform request records differ from the reference")
    costs = defaultdict(list)
    with (generated / name).open(newline="") as stream:
        for row in csv.DictReader(stream):
            size = int(row["support"])
            request = int(row["request"])
            calls = int(row["calls"])
            maps = int(row["maps"])
            if request != len(costs[size]) or calls < 2 * maps or maps < 1:
                raise ValueError("Invalid request order or collision cost")
            costs[size].append(calls)
    if set(costs) != {2**exponent for exponent in range(21)}:
        raise ValueError("Unexpected uniform support grid")
    for row in actual["uniform"]:
        values = costs[row["n"]]
        if len(values) != 256 or row["replications"] != 256:
            raise ValueError("Unexpected number of uniform requests")
        mean = statistics.mean(values)
        se = statistics.stdev(values) / math.sqrt(len(values))
        if row["mean"] != mean or row["se"] != se:
            raise ValueError("Reported mean or standard error is incorrect")
    nonuniform = actual["nonuniform"]
    if sum(nonuniform["counts"]) != 20_000:
        raise ValueError("Unexpected number of nonuniform outputs")
    if nonuniform["explicit_composition_checks"] != 20_000:
        raise ValueError("Incomplete explicit-map checks")
    if nonuniform["target"] != ["8/11", "2/11", "1/22", "1/22"]:
        raise ValueError("Incorrect powered target")
    print("PASS: all numerical records match; means and SEs recomputed.")


def main() -> None:
    """Parse the paths to the generated and reference files."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generated", type=Path, default=Path("generated"))
    parser.add_argument(
        "--reference",
        type=Path,
        default=Path(__file__).resolve().parent / "reference",
    )
    args = parser.parse_args()
    verify(args.generated, args.reference)


if __name__ == "__main__":
    main()

"""Summarize the latency runs as in Table 4.

A run without an output is charged the whole time cap. The speed-up is
the mean over problems of the time of early-abort rejection divided by
that of Collision-map CFTP. The median time is the time by which half of
the problems have an output.
"""

import argparse
import json
from pathlib import Path

import numpy as np

from answers.pools import CONCENTRATIONS, bootstrap_interval

ENDPOINTS = [(4, 1), (2, 1), (3, 1), (5, 1), (4, 3)]


def output_time(row: dict, method: str, k: int, index: int) -> float:
    """Return the time of one output, or infinity if there is none."""
    for output in row["outputs"]:
        if (output["method"], output["k"], output["index"]) == (
            method,
            k,
            index,
        ) and output["seconds"] <= row["cap_seconds"]:
            return output["seconds"]
    return float("inf")


def summarize(rows: list[dict], k: int, index: int) -> str:
    """Return one table row for the given output of both samplers."""
    cap = np.array([row["cap_seconds"] for row in rows])
    finished, medians, clipped = [], [], {}
    for method in ("cftp", "rejection"):
        times = np.array([output_time(row, method, k, index) for row in rows])
        clipped[method] = np.minimum(times, cap)
        finished.append(f"{np.isfinite(times).sum()}")
        median = np.sort(times)[(len(times) - 1) // 2]
        medians.append(
            f"{median:.3g}" if np.isfinite(median) else f">{cap.max()}"
        )
    ratio = clipped["rejection"] / clipped["cftp"]
    low, high = bootstrap_interval(ratio)
    return (
        f"{' / '.join(finished):>10}{' / '.join(medians):>14}"
        f"{ratio.mean():8.2f} [{low:.2f}, {high:.2f}]"
        f"{np.median(ratio):8.2f}"
    )


def main() -> None:
    """Print the table for every model that was timed."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path, default=Path("generated/answers"))
    args = parser.parse_args()
    processing = []
    for path in sorted(args.runs.glob("latency_*.jsonl")):
        with path.open(encoding="utf-8") as stream:
            rows = [json.loads(line) for line in stream]
        print(f"\n{rows[0]['model']} model, CFTP / rejection")
        print(
            f"{'':32}{'finished':>10}{'median (s)':>14}"
            f"{'mean speed-up [95%]':>22}{'median':>8}"
        )
        for k, index in ENDPOINTS:
            name = f"k={k}, output {index}"
            print(f"{name:14}{f'all ({len(rows)})':18}", end="")
            print(summarize(rows, k, index))
            if (k, index) != ENDPOINTS[0]:
                continue
            for group in CONCENTRATIONS:
                part = [r for r in rows if r["concentration"] == group]
                if part:
                    print(f"{'':14}{f'{group} ({len(part)})':18}", end="")
                    print(summarize(part, k, index))
        processing += [
            output["processing_seconds"]
            for row in rows
            for output in row["outputs"]
            if output["method"] == "cftp"
            and (output["k"], output["index"]) in ENDPOINTS
        ]
    if processing:
        print(
            "\nProcessing by CFTP up to an output of the table: median "
            f"{np.median(processing) * 1e6:.3g} microseconds, "
            f"largest {max(processing) * 1e3:.2g} milliseconds"
        )


if __name__ == "__main__":
    main()

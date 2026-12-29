"""Draw Figure 3 from the measured costs.

Panel (a) shows the mean number of generations per exact output for both
samplers and their ratio at k = 4. Panel (b) shows the price of exactness
E[N] / mu_k of Collision-map CFTP on the median problem, and its median
over the 24 non-uniform distributions of Appendix E.
"""

import argparse
import csv
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

from answers.pools import INPUTS, POWERS

BLUE, RED, GRAY = "#2B6CB0", "#CF4A3C", "#7B858C"


def read(path: Path) -> list[dict]:
    """Return the rows of a CSV file."""
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def summary(rows, field, statistic, **match) -> list[float]:
    """Return a statistic of one field for every power."""
    return [
        statistic(
            [
                float(row[field])
                for row in rows
                if int(row["k"]) == k
                and all(row[f] == v for f, v in match.items())
            ]
        )
        for k in POWERS
    ]


def main() -> None:
    """Read both cost tables and draw the panels."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--costs", type=Path, default=Path("generated/answers/costs.csv")
    )
    parser.add_argument(
        "--synthetic",
        type=Path,
        default=Path("synthetic/reference/cost_study.csv"),
    )
    parser.add_argument(
        "--output", type=Path, default=Path("generated/answers")
    )
    args = parser.parse_args()
    rows = read(args.costs)
    synthetic = [r for r in read(args.synthetic) if r["family"] != "uniform"]
    present = [x for x in INPUTS if any(r["inputs"] == x for r in rows)]

    figure = Figure(figsize=(5.5, 1.9), layout="constrained")
    FigureCanvasAgg(figure)
    widths = [1] * len(present) + [1.2]
    axes = figure.subplots(1, len(widths), width_ratios=widths)
    for axis, inputs in zip(axes, present):
        at_four = []
        for field, color in (("rejection", RED), ("cftp", BLUE)):
            values = summary(rows, field, np.mean, inputs=inputs)
            axis.plot(POWERS, values, "o-", color=color, ms=3, lw=1.2)
            at_four.append(values[POWERS.index(4)])
        high, low = at_four
        axis.plot([4, 4], [low, high], color=GRAY, lw=0.8, zorder=1)
        middle = np.sqrt(low * high)
        axis.text(4.1, middle, f"{high / low:.0f}×", fontsize=7, va="center")
        axis.set_title(inputs, fontsize=8)
        axis.set(yscale="log", ylim=(2, 2e7))
        axis.set_yticks([1e1, 1e3, 1e5, 1e7])
    for axis in axes[1:-1]:
        axis.set_yticklabels([])
    axes[0].set_ylabel("Generations per output", fontsize=8)
    axes[0].text(3.2, 1.2e5, "rejection", color=RED, fontsize=7)
    axes[0].text(3.4, 3, "CFTP", color=BLUE, fontsize=7)

    price = axes[-1]
    lines = {
        inputs: summary(rows, "cftp_price", np.median, inputs=inputs)
        for inputs in present
    }
    lines["synthetic inputs"] = summary(synthetic, "ratio", np.median)
    lines["lower bound"] = [1] * len(POWERS)
    for name, values in lines.items():
        style = {"color": BLUE, "marker": "o", "ms": 3, "lw": 1.2}
        if name == "synthetic inputs":
            style["markerfacecolor"] = "white"
        elif name == "lower bound":
            style = {"color": GRAY, "ls": "--", "lw": 1}
        price.plot(POWERS, values, **style)
        # Separate the two lowest names, which would overlap.
        shift = {"7B, MATH500": 3, "lower bound": -4}.get(name, 0)
        price.annotate(
            name,
            (POWERS[-1], values[-1]),
            xytext=(5, shift),
            textcoords="offset points",
            va="center",
            fontsize=7,
        )
    price.set(ylim=(0, None), yticks=[1, 5, 10])
    price.set_ylabel(r"$\mathbb{E}N/\mu_k$", fontsize=8)
    for axis in axes:
        axis.set_xticks(POWERS)
        axis.set_xlabel("Power $k$", fontsize=8)
        axis.tick_params(labelsize=7)
        axis.spines[["top", "right"]].set_visible(False)
        axis.grid(axis="y", alpha=0.2, lw=0.5)
    args.output.mkdir(parents=True, exist_ok=True)
    for name in ("figure3.pdf", "figure3.png"):
        figure.savefig(args.output / name, dpi=200)


if __name__ == "__main__":
    main()

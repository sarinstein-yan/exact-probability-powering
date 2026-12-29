"""Reproduce Figure 2 and its numerical data from independent integer draws."""

import argparse
import csv
import json
import math
import random
import statistics
from collections.abc import Callable, Sequence
from fractions import Fraction
from pathlib import Path

import matplotlib as mpl
import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

DEFAULT_SEED = 42
UNIFORM_REQUESTS = 256
NONUNIFORM_REQUESTS = 20_000


def sample_square(
    draw: Callable[[], int], support: Sequence[int] | None = None
) -> tuple[int, int, int]:
    """Return an exact squared-law label, draw count, and map count.

    The default and exceptions represent the entire backward composition.
    A new, older map is composed on the right. If ``support`` is supplied,
    explicit replay on every support label checks every intermediate map
    and the coalescence decision independently of the dictionary update.
    """
    default = None
    exceptions = None
    recorded_maps = []
    calls = 0
    map_count = 0
    while True:
        seen = set()
        while True:
            winner = draw()
            calls += 1
            if winner in seen:
                break
            seen.add(winner)
        fixed = seen - {winner}
        map_count += 1
        if exceptions is None:
            default = winner
            exceptions = {label: label for label in fixed}
        else:
            old_exceptions = exceptions
            new_default = old_exceptions.get(winner, default)
            exceptions = {}
            for label in fixed:
                value = old_exceptions.get(label, default)
                if value != new_default:
                    exceptions[label] = value
            default = new_default
        if support is not None:
            recorded_maps.append((winner, fixed))
            explicit = []
            for start in support:
                value = start
                for target, fixed_labels in reversed(recorded_maps):
                    if value not in fixed_labels:
                        value = target
                explicit.append(value)
            compressed = [exceptions.get(x, default) for x in support]
            if compressed != explicit:
                raise RuntimeError("Dictionary and explicit maps disagree")
            if (not exceptions) != (len(set(explicit)) == 1):
                raise RuntimeError("Coalescence certificates disagree")
        if not exceptions:
            return default, calls, map_count


def first_repeat_law(probabilities: Sequence[Fraction]) -> list[Fraction]:
    """Enumerate all distinct prefixes before a first repeat, exactly."""
    result = [Fraction(0) for _ in probabilities]

    def visit(seen: set[int], probability: Fraction) -> None:
        for label, mass in enumerate(probabilities):
            if label in seen:
                result[label] += probability * mass
            else:
                visit(seen | {label}, probability * mass)

    visit(set(), Fraction(1))
    if sum(result) != 1:
        raise RuntimeError("First-repeat probabilities are not normalized")
    return result


def simulate(seed: int) -> tuple[dict, list[list[int]]]:
    """Run all 21 uniform conditions followed by the four-label condition.

    A single Random instance supplies the draws in this fixed order.
    """
    rng = random.Random(seed)
    rows = []
    summaries = []
    for exponent in range(21):
        size = 2**exponent
        costs = []

        def draw_uniform() -> int:
            return rng.randrange(size)

        for request in range(UNIFORM_REQUESTS):
            _, calls, maps = sample_square(draw_uniform)
            costs.append(calls)
            rows.append([size, request, calls, maps])
        summaries.append(
            {
                "n": size,
                "replications": len(costs),
                "mean": statistics.mean(costs),
                "se": statistics.stdev(costs) / math.sqrt(len(costs)),
            }
        )
    probabilities = [Fraction(1, 2), Fraction(1, 4)] + [Fraction(1, 8)] * 2
    integer_labels = [0, 0, 0, 0, 1, 1, 2, 3]
    frequencies = [0] * 4

    def draw_nonuniform() -> int:
        return integer_labels[rng.randrange(8)]

    for _ in range(NONUNIFORM_REQUESTS):
        label, _, _ = sample_square(draw_nonuniform, range(4))
        frequencies[label] += 1
    normalizer = sum(mass * mass for mass in probabilities)
    target = [mass * mass / normalizer for mass in probabilities]
    winner = first_repeat_law(probabilities)
    summary = {
        "seed": seed,
        "uniform": summaries,
        "nonuniform": {
            "source": list(map(str, probabilities)),
            "target": list(map(str, target)),
            "first_repeat": list(map(str, winner)),
            "counts": frequencies,
            "replications": NONUNIFORM_REQUESTS,
            "explicit_composition_checks": NONUNIFORM_REQUESTS,
        },
    }
    return summary, rows


def write_data(summary: dict, rows: list[list[int]], output: Path) -> None:
    """Save all uniform request costs and the nonuniform output counts."""
    output.mkdir(parents=True, exist_ok=True)
    (output / "summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    with (output / "uniform_requests.csv").open(
        "w", encoding="utf-8", newline=""
    ) as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["support", "request", "calls", "maps"])
        writer.writerows(rows)


def plot_figure(summary: dict, output: Path) -> None:
    """Draw the two manuscript panels with pointwise two-SE error bars."""
    style = {
        "font.family": "serif",
        "font.size": 8,
        "axes.labelsize": 8,
        "legend.fontsize": 7,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
    }
    with mpl.rc_context(style):
        figure = Figure(figsize=(5.5, 2.02), layout="constrained")
        FigureCanvasAgg(figure)
        axes = figure.subplots(1, 2)
        uniform = summary["uniform"]
        size = np.array([row["n"] for row in uniform])
        mean = np.array([row["mean"] for row in uniform])
        error = np.array([row["se"] for row in uniform])
        axes[0].errorbar(
            size,
            mean / np.sqrt(size),
            yerr=2 * error / np.sqrt(size),
            fmt="o",
            ms=2.5,
            elinewidth=0.7,
            color="#245A81",
            label="Collision-map CFTP (empirical)",
        )
        axes[0].axhline(
            8 / 3 * math.sqrt(math.pi / 2),
            ls="--",
            lw=1,
            color="#62666B",
            label="Asymptotic limit (3.342)",
        )
        axes[0].set(
            xscale="log",
            xlabel="Uniform support size $n$",
            ylabel=r"Mean samples / $\sqrt{n}$",
            ylim=(1.8, 4.8),
        )
        axes[0].legend(frameon=False, loc="lower right")
        axes[0].set_xticks(
            [1, 1e2, 1e4, 1e6], ["$10^0$", "$10^2$", "$10^4$", "$10^6$"]
        )
        nonuniform = summary["nonuniform"]
        count = nonuniform["replications"]
        frequency = np.array(nonuniform["counts"]) / count
        target = [float(Fraction(x)) for x in nonuniform["target"]]
        winner = [float(Fraction(x)) for x in nonuniform["first_repeat"]]
        positions = np.arange(4)
        axes[1].bar(
            positions - 0.17,
            target,
            width=0.34,
            color="#D1DCE4",
            label="Powered target $q_2$ (analytic)",
        )
        axes[1].bar(
            positions + 0.17,
            winner,
            width=0.34,
            color="#E6C6AC",
            label="First-collision law (analytic)",
        )
        axes[1].errorbar(
            positions - 0.17,
            frequency,
            yerr=2 * np.sqrt(frequency * (1 - frequency) / count),
            fmt="o",
            ms=3,
            color="#245A81",
            elinewidth=0.8,
            label="Collision-map CFTP (empirical)",
        )
        axes[1].set(
            xticks=positions,
            xticklabels=["1", "2", "3", "4"],
            xlabel="Label",
            ylabel="Output probability",
            ylim=(0, 0.92),
        )
        axes[1].legend(frameon=False, loc="upper right", fontsize=6.6)
        for axis in axes:
            axis.grid(axis="y", alpha=0.15, lw=0.5)
            axis.set_axisbelow(True)
        figure.savefig(
            output / "theory_validation.pdf",
            metadata={"CreationDate": None, "ModDate": None},
        )
        figure.savefig(output / "theory_validation.png", dpi=180)


def main() -> None:
    """Parse the output directory and regenerate every numerical result."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--output", type=Path, default=Path("generated"))
    args = parser.parse_args()
    summary, rows = simulate(args.seed)
    write_data(summary, rows, args.output)
    plot_figure(summary, args.output)
    print(json.dumps(summary["nonuniform"], indent=2))
    print(f"Uniform requests: {len(rows)}")
    print(f"Uniform source draws: {sum(row[2] for row in rows)}")


if __name__ == "__main__":
    main()

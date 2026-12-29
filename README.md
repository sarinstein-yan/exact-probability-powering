# Exact Probability Powering from Samples Alone at the Collision Scale

[![arXiv](https://img.shields.io/badge/arXiv-2612.47133---?logo=arXiv&labelColor=b31b1b&color=grey)](https://arxiv.org/abs/2612.47133)
[![ICLR 2027](https://img.shields.io/badge/ICLR-2027---?labelColor=3b5998&color=grey)](https://openreview.net/forum?id=KegWkHURAG)
[![Lean 4](https://img.shields.io/badge/Lean_4-formal_proofs---?labelColor=2d3748&color=grey)](lean)

Xianquan Yan, Kehan Liu, Zhaoyun Chen, Kenji Kawaguchi, Ching Hua Lee<br>
National University of Singapore

Code and formal proofs for the
[ICLR 2027 paper](https://arxiv.org/abs/2612.47133). Given an integer
$k\geq2$ and independent samples from an unknown discrete distribution $p$,
**Collision-map CFTP** returns an exact sample from $q_k$, the distribution
proportional to $p^k$. This is sampling at temperature $1/k$ without access to
the probabilities.

On a million equally likely outcomes at temperature $1/2$, it uses about 3,400
samples per output on average, whereas rejection sampling needs about 2,100,000.
No sampler that is exact for every distribution can beat it on any input by more
than a factor depending only on $k$. All theorems are formally verified in
Lean 4.

<p align="center">
  <img src="assets/collision_map.png" width="800" alt="A block of samples defines a map, renaming labels reverses a move, and new blocks act before earlier ones">
</p>

**The construction at k = 2.** (a) Label $b$ is the first to appear twice and
wins the block. The collision map keeps the other seen label $a$ in place and
sends every remaining label to $b$. (b) Renaming $y$ as $x$ turns a block that
sends $x$ to $y$ into one that sends $y$ to $x$, and only changes $p_y^2$ to
$p_x^2$ in its probability. The map therefore preserves $q_2$. (c) Each new
block acts before the earlier ones. After two blocks every starting label
reaches $b$, so the sampler returns $b$.

## Contents

| Part of the paper | Code | Runs on |
|---|---|---|
| Figure 2 | `reproduce.py`, `verify.py` | CPU |
| Appendix E, Table 2 | `synthetic/` | CPU |
| Section 7, Figure 3, Appendix F | `answers/` | GPU for generations, then CPU |
| All theorems, lemmas and propositions | `lean/` | CPU |

To use the sampler on your own source, start from `answers/incremental.py`.
It has no dependencies and reads one label at a time. A label can be any
hashable value except `None`.

```python
from answers.incremental import CollisionMapCFTP

sampler = CollisionMapCFTP(k=4)
output = None
while output is None:
    output = sampler.feed(draw_label())  # any IID source of labels
```

## Setup

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) and run
all commands from this directory. `.python-version` specifies Python, and
`uv.lock` pins the dependencies to public PyPI releases.

```sh
uv sync --locked --group synthetic
```

The `synthetic` group adds Numba and SciPy, which `reproduce.py` does not
need. Only `answers/generate.py` and `answers/latency.py` use a different
environment, described below. Results are written to `generated/`, and every
program has a `--help` option.

## Figure 2: cost and output law at k = 2

```sh
uv run --locked python reproduce.py
uv run --locked python verify.py
```

The first program takes less than a minute on a laptop. It writes the figure
(`theory_validation.pdf` and `.png`), the cost of every uniform request
(`uniform_requests.csv`), and the means, standard errors and output counts
(`summary.json`). Run `reproduce.py` with its default seed to match the
files in `reference/`. Then `verify.py` checks the records for an exact match
and recomputes the means and standard errors.

For each support size `2**j`, `j = 0, ..., 20`, the program draws 256 outputs
from the uniform source. The left panel shows the mean number of samples
divided by the square root of the support size, with two-standard-error bars,
and the analytic limit `(8/3) * sqrt(pi/2)`. The right panel uses 20,000
outputs from the source `(1/2, 1/4, 1/8, 1/8)`, whose powered target is
`(16, 4, 1, 1)/22`. For each of these outputs, the program also applies all
sampled maps to every starting label and checks the stored composition and
the stopping time. The law of the first-collision winner is enumerated in
rational arithmetic.

Every sample is counted, including the one that completes a collision.

## Appendix E: cost and output law on synthetic inputs

```sh
uv run --locked --group synthetic python -m synthetic.cost_study
uv run --locked --group synthetic python -m synthetic.exactness
uv run --locked --group synthetic python -m synthetic.verify_synthetic
uv run --locked --group synthetic python -m synthetic.uniform_recursion
```

The first two programs use about 6 CPU-minutes together. Every seed is derived
from a fixed number and the name of the condition, so the results do not
depend on the number of `--workers`. `verify_synthetic` compares them with
`synthetic/reference/`: integers and strings exactly, floating-point values to
a relative 1e-12. Timings are not compared.

- `sampler.py`: the source distributions, the lower bound mu_k of Theorem 2 by
  numerical integration, and compiled versions of Collision-map CFTP, the
  first-collision shortcut and early-abort rejection. Geometric sources are
  sampled by inversion, without a cutoff.
- `cost_study.py`: E[N] / mu_k on 39 distributions, for k = 2, ..., 6 and, on
  the 14 distributions with at most 64 labels, also for k = 7 and 8. Each of
  the 223 conditions draws 10,000 outputs, or at least 200 when 50 million
  samples are used first. The program prints the measured rows of Table 2 and
  the comparison with early-abort rejection.
- `exactness.py`: one million consecutive outputs for each of four sources and
  k = 2, ..., 5, with chi-square tests of the output law and of disjoint
  pairs, a permutation test of adjacent pairs, and a Holm correction over all
  48 tests. The same fit test is applied to the first-collision shortcut.
- `uniform_recursion.py`: the exact recursion of Appendix B.3 next to the
  measured costs on uniform sources with at most 32 labels.

## Section 7 and Appendix F: language-model answers

### Generations

`answers/generate.py` produces the answer pools, which are not included here,
and `answers/latency.py` the runs with live generation. Both need vLLM and one
GPU with 24 GB of memory:

```sh
uv venv --python 3.12 .venv-vllm
uv pip install --python .venv-vllm -r answers/requirements-vllm.txt
.venv-vllm/bin/python -m answers.generate --model 7b
.venv-vllm/bin/python -m answers.generate --model 1.5b
```

The models and benchmarks are downloaded from Hugging Face at fixed revisions,
listed with the prompt in `answers/problems.py`. By default the program draws
as many generations as in the paper: 47,296 for the 7B model and 163,648 for
the 1.5B model. `--limit` sets a smaller number per benchmark, and an
interrupted run continues where it stopped. `answers/labels.py` maps each
generation to its answer label.

### Costs, hybrid and bias

The following programs simulate the samplers on the recorded pools. Each of
them needs less than ten CPU-minutes:

```sh
uv run --locked --group synthetic python -m answers.costs
uv run --locked --group synthetic python -m answers.figure
uv run --locked --group synthetic python -m answers.hybrid
uv run --locked --group synthetic python -m answers.bias
```

- `costs.py`: Table 3 and the price of exactness E[N] / mu_k (Appendix F.2).
- `figure.py`: Figure 3, from the output of `costs.py`.
- `hybrid.py`: the exact hybrid of both samplers (Appendix F.4), with its cost
  relative to the cheaper fixed sampler, averaged over the answer
  distributions, and the tests of `synthetic/exactness.py`.
- `bias.py`: the bias of CALM's batch method and of the first-collision
  shortcut on the MATH500 answers of the 7B model (Appendix F.5). The two
  exact rows of Table 5 come from `costs.py`.

### Latency

```sh
.venv-vllm/bin/python -m answers.latency --model 1.5b
.venv-vllm/bin/python -m answers.latency --model 7b
uv run --locked python -m answers.latency_table
```

`latency.py` chooses problems by the concentration of their recorded answers,
so it needs the full pools of the model. It times both samplers on a common
stream of fresh generations (Appendix F.3). `latency_table.py` prints Table 4.
The paper reports timings on one NVIDIA RTX A5000 per model.

## Lean 4 formalization

`lean/` contains the complete proofs, fixed versions of Lean and of all
dependencies, a map from the paper to the Lean declarations, and a program
that checks the axioms used. `lean/README.md` explains how to build and check
them, and `lean/CORRESPONDENCE.md` explains the quantifiers and cost
definitions behind the central results.

## Style and file integrity

```sh
uv run --locked --group checks ruff check .
uv run --locked --group checks ruff format --check .
uv run --locked --group checks pycodestyle *.py answers synthetic
sha256sum -c SHA256SUMS
```

`SHA256SUMS` covers every other file of the repository.

## Citation

```bibtex
@inproceedings{yan2027powering,
  title={Exact Probability Powering from Samples Alone at the Collision Scale},
  author={Yan, Xianquan and Liu, Kehan and Chen, Zhaoyun and Kawaguchi, Kenji
          and Lee, Ching Hua},
  booktitle={International Conference on Learning Representations (ICLR)},
  year={2027},
  eprint={2612.47133},
  archivePrefix={arXiv},
  primaryClass={cs.DS},
  url={https://arxiv.org/abs/2612.47133}
}
```

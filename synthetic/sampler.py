"""Source distributions and compiled exact samplers.

The samplers are Collision-map CFTP and early-abort rejection. They only
compare labels drawn from the source and never read the probabilities.
Only the simulated source knows its own distribution, as any simulated
oracle must. Geometric sources are generated on the whole of
{0, 1, 2, ...}, with no truncation.
"""

import hashlib
import math

import numpy as np
from numba import njit
from scipy.integrate import quad
from scipy.special import gammainc

UNIFORM, GEOMETRIC, FINITE = 0, 1, 2


class Distribution:
    """A source distribution, given by a specification dictionary."""

    def __init__(self, spec: dict):
        self.spec = dict(spec)
        self.name = spec["name"]
        self.kind = spec["kind"]
        self.n = spec.get("n", 0)
        self.p = None
        self.groups = None
        if self.kind == "uniform":
            self.groups = (np.array([1 / self.n]), np.array([self.n]))
            if self.n <= 10000:
                self.p = np.full(self.n, 1 / self.n)
        elif self.kind == "geometric":
            self.mean = spec["mean"]
            self.r = 1 - 1 / self.mean
            self.n = 0
        elif self.kind == "zipf":
            self.p = np.arange(1, self.n + 1, dtype=float) ** (-spec["s"])
            self.p /= self.p.sum()
        elif self.kind == "heavy_head":
            h, tail = spec["h"], spec["tail_n"]
            self.n = tail + 1
            self.groups = (np.array([h, (1 - h) / tail]), np.array([1, tail]))
            self.p = np.r_[h, np.full(tail, (1 - h) / tail)]
        elif self.kind == "dyadic":
            levels = spec["levels"]
            masses = np.array([1 / (levels * 2**j) for j in range(levels)])
            self.groups = (masses, 2 ** np.arange(levels))
            self.p = np.repeat(*self.groups)
            self.n = len(self.p)
        elif self.kind == "answer_like":
            tail = np.arange(1, spec["tail_n"] + 1, dtype=float)
            tail **= -spec["s"]
            tail *= (1 - sum(spec["head"])) / tail.sum()
            self.p = np.r_[spec["head"], tail]
            self.n = len(self.p)
        elif self.kind == "finite":
            self.p = np.array(spec["p"], float)
            self.p /= self.p.sum()
            self.n = len(self.p)
        else:
            raise ValueError(self.kind)
        if self.p is not None:
            self.cdf = np.cumsum(self.p)
            self.cdf[-1] = 1.0
        else:
            self.cdf = np.empty(0)
        if self.groups is None and self.p is not None:
            self.groups = (self.p, np.ones(len(self.p)))

    def power_sum(self, j: int) -> float:
        """Return the sum of p_x ** j over the support."""
        if self.kind == "geometric":
            return (1 / self.mean) ** j / (-math.expm1(j * math.log(self.r)))
        return float(np.sum(self.groups[1] * self.groups[0] ** j))

    def mu(self, k: int) -> tuple[float, float]:
        """Return the Thm 2 lower bound mu_k and its quadrature error.

        mu_k is the expected number of draws until some label has appeared
        k times. It is computed by Poissonization as the integral of the
        probability that no label has reached k arrivals by time t. For a
        geometric source, labels whose mass is below 1e-16 are dropped
        from this integral only.
        """
        if self.kind == "geometric":
            terms = int(math.ceil(math.log(1e-16) / math.log(self.r))) + 1
            p = (1 / self.mean) * self.r ** np.arange(terms)
            weights = np.ones(terms)
        else:
            p, weights = self.groups
        scale = self.power_sum(k) ** (1 / k)

        def survival(x):
            # gammainc(k, z) is P(Poisson(z) >= k), stable for tiny z.
            with np.errstate(divide="ignore"):
                logs = np.log1p(-gammainc(k, p * (x / scale)))
            return math.exp(float(np.sum(weights * logs)))

        value, error = quad(
            survival, 0, max(60, k * 8), epsabs=1e-9, epsrel=2e-9, limit=250
        )
        return value / scale, error / scale

    def rejection_cost(self, k: int) -> float:
        """Return the expected draws per output of early-abort rejection.

        An attempt draws labels until one differs from the first or k of
        them agree, and it succeeds with probability sum_x p_x ** k.
        """
        draws = 2 + sum(self.power_sum(j) for j in range(2, k))
        return draws / self.power_sum(k)

    def target(self, k: int, tail_bin: int | None = None) -> np.ndarray:
        """Return q_k; geometric labels >= tail_bin share one cell."""
        if self.kind == "geometric":
            r = self.r**k
            head = (1 - r) * r ** np.arange(tail_bin)
            return np.r_[head, r**tail_bin]
        q = self.p**k
        return q / q.sum()

    def kernel_args(self) -> tuple:
        """Return the source description used by the compiled draws."""
        if self.kind == "uniform":
            return UNIFORM, self.n, self.cdf, 0.0
        if self.kind == "geometric":
            return GEOMETRIC, 0, self.cdf, np.log(self.r)
        return FINITE, self.n, self.cdf, 0.0


def derive_seed(*parts) -> np.uint64:
    """Return a 64-bit seed from the SHA-256 hash of the given parts."""
    text = "|".join(map(str, parts)).encode()
    value = int.from_bytes(hashlib.sha256(text).digest()[:8], "little")
    return np.uint64(value or 1)


@njit(cache=True)
def _uniform01(state):
    """Advance an xorshift64* generator; return (state, U[0, 1))."""
    x = state
    x ^= x >> np.uint64(12)
    x ^= x << np.uint64(25)
    x ^= x >> np.uint64(27)
    y = x * np.uint64(2685821657736338717)
    return x, float(y >> np.uint64(11)) * (1.0 / 9007199254740992.0)


@njit(cache=True)
def _draw(state, kind, n, cdf, log_ratio):
    """Return (state, label): one independent draw from the source."""
    state, u = _uniform01(state)
    if kind == 0:
        return state, int(u * n)
    if kind == 1:
        return state, int(np.log1p(-u) / log_ratio)
    return state, np.searchsorted(cdf, u, side="right")


@njit(cache=True)
def _collision_block(state, kind, n, cdf, log_ratio, k):
    """Draw until some label appears k times.

    Returns (state, winner, losers, draws); ``losers`` counts every
    other label seen in the block.
    """
    counts = {np.int64(-1): np.int64(0)}
    del counts[np.int64(-1)]
    draws = 0
    while True:
        state, y = _draw(state, kind, n, cdf, log_ratio)
        draws += 1
        c = counts.get(y, 0) + 1
        if c == k:
            if y in counts:
                del counts[y]
            return state, y, counts, draws
        counts[y] = c


@njit(cache=True)
def run_sampler(kind, n, cdf, log_ratio, k, outputs, seed, first_only):
    """Return labels, draws and map counts of consecutive outputs.

    With ``first_only`` false, each output is one run of Collision-map
    CFTP (Algorithm 1). Each block defines the map that sends its losers
    to themselves and every other label to its winner. Maps are composed
    backward, the newest on the right, as a default value plus
    exceptions. The run stops once the composition is constant, and its
    value is the output. With ``first_only`` true, each output is the
    winner of a single block, the biased first-collision shortcut.
    The generator state at the end is also returned, so a long stream
    can be split into checkpoints without changing any output.
    """
    state = np.uint64(seed)
    labels = np.empty(outputs, dtype=np.int64)
    draws = np.empty(outputs, dtype=np.int64)
    maps = np.empty(outputs, dtype=np.int64)
    for i in range(outputs):
        state, winner, losers, used = _collision_block(
            state, kind, n, cdf, log_ratio, k
        )
        count = 1
        if not first_only:
            default = winner
            exceptions = {np.int64(-1): np.int64(0)}
            del exceptions[np.int64(-1)]
            for x in losers:
                exceptions[x] = x
            while len(exceptions):
                state, winner, losers, block_draws = _collision_block(
                    state, kind, n, cdf, log_ratio, k
                )
                used += block_draws
                count += 1
                new_default = exceptions.get(winner, default)
                updated = {np.int64(-1): np.int64(0)}
                del updated[np.int64(-1)]
                for x in losers:
                    value = exceptions.get(x, default)
                    if value != new_default:
                        updated[x] = value
                exceptions = updated
                default = new_default
            winner = default
        labels[i] = winner
        draws[i] = used
        maps[i] = count
    return labels, draws, maps, state


@njit(cache=True)
def run_rejection(kind, n, cdf, log_ratio, k, outputs, seed):
    """Return labels and draws of consecutive early-abort rejections.

    Each attempt compares new draws with its first label and is dropped
    at the first mismatch. The output is the first label that is drawn k
    times within one attempt. The generator state at the end is also
    returned.
    """
    state = np.uint64(seed)
    labels = np.empty(outputs, dtype=np.int64)
    draws = np.empty(outputs, dtype=np.int64)
    for i in range(outputs):
        used = 0
        agreeing = 0
        while agreeing < k:
            state, first = _draw(state, kind, n, cdf, log_ratio)
            used += 1
            agreeing = 1
            while agreeing < k:
                state, y = _draw(state, kind, n, cdf, log_ratio)
                used += 1
                if y != first:
                    break
                agreeing += 1
        labels[i] = first
        draws[i] = used
    return labels, draws, state


@njit(cache=True)
def replay(kind, n, cdf, log_ratio, draws, seed):
    """Return the next ``draws`` labels of the source from a given state.

    Called with the state a sampler started from, it returns the labels
    which that sampler has read.
    """
    state = np.uint64(seed)
    labels = np.empty(draws, dtype=np.int64)
    for i in range(draws):
        state, labels[i] = _draw(state, kind, n, cdf, log_ratio)
    return labels

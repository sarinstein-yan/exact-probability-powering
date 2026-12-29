# Reading the main paper-to-Lean correspondences

All paths below are relative to this directory. The full statement map is
`STATEMENT_MAP.csv`. The following notes concern mathematical meaning,
separately from compilation and the transitive axiom audit.

## Universal lower bound

`ProbabilityPowering/CausalOracle.lean` defines `CausalOracleAlgorithm Seed α` using a
measurable stopping count, output, and finite-prefix causality. Neither the
algorithm nor its independent random-seed law has a source-distribution
parameter. `randomizedOracleLaw ν p` is the product of that fixed seed law
and the IID source stream.

In `ProbabilityPowering/UniversalExactness.lean`, `A.UniversallyExact ν k hk` quantifies
over **every** `p : PMF α` after fixing `A`, `ν`, and `k`. It requires almost
sure termination and the powered output law at each source; it does not
require finite expected cost. The seed space is an arbitrary measurable
space. The alphabet is countable, has decidable equality and measurable
singletons; the lower bound assumes at least two possible labels. These
conditions model the paper's discrete sampling interface. No full-support,
finite-support or rational-mass assumption is imposed.

`universallyExact_returnedCount_ae_ge` proves output multiplicity at every
fixed source, allowing the exceptional null set to depend on the source.
`universallyExact_callTime_ae_ge_collision` compares stopping counts on the
**same sample stream**. `ProbabilityPowering/UniversalCost.lean` integrates this inequality
in extended nonnegative reals, so competitors with infinite expected cost
are included. The algorithm class permits more label-dependent operations
than equality alone; proving the lower bound on this larger class also
implies the stated sample-only lower bound.

## General fixed-power limits and sample cost

Lean's `uniformSource n` has `n + 1` labels, so
`uniformPowerScale n k = (n + 1)^(1 - 1/k)`. In each limit we fix an
integer `k >= 2` and let the population size tend to infinity.

`ProbabilityPowering/UniformPowerStoppingLimit.lean` proves the two stopping masses, the
map-count mean limit, and `tendsto_uniformPowerMeanOracleCost_ratio` with
the paper's coefficient `(k + 1 - r_k) kappa_k`. Here `r_k` is the integral of
`exp(-product X_i)` under independent Weibull laws, as defined in
`ProbabilityPowering/OracleIntersectionMixedLimit.lean`; `kappa_k` is the collision-mean
coefficient proved in `ProbabilityPowering/UniformPowerMean.lean`.

The expectation limit is not inferred from weak convergence alone.
`ProbabilityPowering/UniformPowerTailLimit.lean` bounds the **entire** late tail sum and
proves it vanishes. The exact tail decomposition then gives mean convergence.
`ProbabilityPowering/CFTPUniformIntegrability.lean` separately supplies a uniform
tail-expectation criterion. Finiteness is proved before the relevant
extended integrals are used as real expectations.

We count all samples drawn from the source. In `ProbabilityPowering/OracleCost.lean`,
`oracleCallTime` is the smallest consumed prefix containing complete
sequential collision blocks whose backward maps have coalesced; it is
infinite if no such prefix exists. Its almost-sure equality to the stopped
sum of block lengths is proved, including each terminal collision draw.
`oracleCost_wald_raw` expresses all three expectations on the original
IID stream. `ProbabilityPowering/UniformCost.lean` proves integrability and defines
`meanOracleCost` from that count.

## Joint growth

`ProbabilityPowering/JointGrowthConstants.lean` and `ProbabilityPowering/JointGrowthPopulation.lean` use
the exact constants `b = (8/3) exp(-1/4) > 2` and population
`ceil(exp(9k/25))`. `ProbabilityPowering/JointGrowthLowerBound.lean` subtracts one when
passing this population to `uniformSource`; `jointGrowth_source_card`
verifies the resulting cardinality.

`jointGrowthMeanMapCount_eq` identifies the quantity with the original
sampler's map count on its IID stream. The pair-merger probability is
defined from that algorithm's actual collision map, and the proof transfers
fixed-time forward-map bounds to backward CFTP, without identifying the
two stopping processes pathwise.

`jointGrowthMeanMapCount_eventual_lower` proves the real epsilon version
of the lower bound, without assuming bounded normalized expectations.
`jointGrowthMeanMapCount_liminf` also proves the extended-real liminf is
at least one half. The cost-constant consequence follows using the exact
Wald identity and positive collision mean; the natural-number embedding
gives the same result on one fixed countably infinite alphabet.

This is the paper's construction-specific obstruction for constants valid
uniformly over support sizes. It is not a lower bound for every sampler,
or for every fixed finite alphabet, and does not exchange the fixed-power
population limit with a simultaneous limit.

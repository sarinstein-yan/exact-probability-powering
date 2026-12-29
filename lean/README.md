# Lean 4 formalization

The Lean sources formalize the paper's mathematical results under the IID
sampling model. They cover every theorem, lemma and proposition, as well as
the unnumbered calculations on exactness and sample complexity, the
universal lower bound, implementation and memory bounds,
square and general fixed-power uniform asymptotics, binary results,
finite-uniform recursions and joint growth.

## Where each result is formalized

Declarations are in the namespace `ProbabilityPowering`; files are under `ProbabilityPowering/`.

| Result in the paper | Main Lean declarations | File |
|---|---|---|
| Algorithm 1, Collision-map CFTP | `oracleOutput`, `oracleCallTime`, `ExceptionMap` | `OracleExecution.lean`, `OracleCost.lean`, `CollisionMap.lean` |
| Theorem 1, Exact sampling with cost at the collision scale | `powerFactory_general`, `powerFactory_uniform_constant`, `square_meanOracleCost_bounds` | `PowerFactory.lean`, `SquareCost.lean` |
| Theorem 2, An instancewise lower bound for universal exact samplers | `CausalOracleAlgorithm.universallyExact_returnedCount_ae_ge`, `CausalOracleAlgorithm.universallyExact_callTime_ae_ge_collision`, `CausalOracleAlgorithm.universallyExact_meanCalls_ge_collision`, `CausalOracleAlgorithm.universallyExact_instancewise_comparison`, `collisionSamplerAlgorithm_universallyExact` | `UniversalExactness.lean`, `UniversalCost.lean`, `SamplerCausality.lean` |
| Lemma 3, Bounded expected image size | `blockSeenIntersection_collision_mean_le`, `forwardBlockImage_collision_mean_le` | `BlockIntersection.lean`, `ForwardBlocks.lean` |
| Proposition 4, Uniform-input square cost | `uniform_square_core_limits` | `UniformSquareCore.lean` |
| Lemma 5, Two-sided collision-time bound | `meanCollisionTime_bounds` | `CollisionExpectation.lean` |
| Lemma 6, Detailed balance | `collisionKernel_detailed_balance`, `collisionKernel_invariant` | `CollisionKernel.lean`, `CollisionStopping.lean` |
| Lemma 7, Exact default-and-exception update | `ExceptionMap.represents_backward`, `ExceptionMap.keys_empty_iff_constant` | `CollisionMap.lean` |
| Lemma 8, Pair contraction | `pairContractionDelta_pos`, `pair_merge_lower_small`, `pair_merge_lower_large` | `PairContraction.lean` |
| Lemma 9, Independent blocks remove support-size dependence | `forwardBlockImage_excess_le`, `forwardBlockImage_mean_step` | `ForwardBlocks.lean`, `ImageIteration.lean` |
| Lemma 10, Finite backward coalescence | `cftpTime_geometric_tail`, `meanMapCount_le_coalescenceConstant` | `BackwardTail.lean`, `TailMean.lean` |
| Lemma 11, Nonwinning labels for squaring | `square_exemption_probability_le` | `SquareExemptionProbability.lean` |
| Proposition 12, Two-label boundary | `binary_oracle_meanMapCount`, `fairBinary_mean_maps` | `BinaryBoundary.lean` |
| Proposition 13, Uniform-input asymptotics | `tendsto_uniformPowerMeanMapCount`, `tendsto_uniformPowerMeanOracleCost_ratio` | `UniformPowerStoppingLimit.lean` |
| Proposition 14, A support-uniform constant must grow faster than 2^k | `jointGrowthMeanMapCount_liminf` | `JointGrowthLowerBound.lean` |
| Exact stopped output and the cost identity E[N] = mu_k E[T] | `cftp_tv_zero_from_coupling`, `meanOracleCost_wald` | `FiniteTimeCoupling.lean`, `UniformCost.lean` |
| The first label to appear k times is not distributed as q_k in general | `raw_firstCollisionWinner_counterexample` | `MainTextCorollaries.lean` |
| Expected cost of early-abort rejection | `meanGroupOracleCost_formula` | `GroupRejection.lean` |
| Finite-uniform recursion and the three-label values 26/9, 225/91, 50/7 | `uniformRemainingMaps_recursion`, `uniformThreeSquare_meanOracleCost` | `UniformRemainingMean.lean`, `UniformThreeSquare.lean` |

`STATEMENT_MAP.csv` is the complete index: 90 groups covering all 367
declarations checked by `MainTheorems.lean`. Each group gives the result of the
paper it belongs to, or states the unnumbered result in words.
`CORRESPONDENCE.md` explains the quantifiers, expectation limits and sample-cost
definitions behind three central results.

`ProbabilityPowering.lean` imports all 299 proof modules, including mathematical dependencies
and auxiliary results.

## Build from source

Install Elan using the official Lean installation instructions at
https://lean-lang.org/install/. Also install Git and Node.js/npm. Elan selects
Lean 4.27.0 from `lean-toolchain`; `lake-manifest.json` fixes Mathlib and eight
transitive dependencies. Lake is included with Lean. Do not run `lake update`.

From this `lean/` directory in a fresh extraction, run:

```sh
lean --version
lake --version
node tools/bootstrap-pinned-dependencies.mjs
(cd .lake/packages/proofwidgets && lake --no-cache --wfail build)
lake --no-cache --wfail build
lake env lean -DwarningAsError=true MainTheorems.lean
lake env lean -DwarningAsError=true audit/AxiomAudit.lean
node tools/bootstrap-pinned-dependencies.mjs --verify-only
```

The bootstrap downloads source at the exact pinned commits and verifies
existing checkouts without resetting them. The ProofWidgets step builds its
JavaScript locally. All imported project and external mathematical modules
are then compiled from source; do not run `lake exe cache get` for this route.
The official Lean compiler and its standard library are the fixed toolchain,
not rebuilt by these commands. Source compilation needs internet for setup,
substantial disk space, and much longer than numerical reproduction.

`--wfail` makes build warnings fail the build. The separate audit checks
every project-owned declaration, including private and generated declarations,
in the kernel's checked environment and follows its transitive axiom
dependencies. The final lines must report only `propext`, `Classical.choice`,
and `Quot.sound`, followed by:

```text
AXIOM_AUDIT_OK modules=299 declarations=4793 theorems=4089 entries=367
```

In particular, `sorryAx` or a new research-specific axiom makes the audit fail.
The theorem count includes generated helpers.

## File integrity

From the parent directory, run `sha256sum -c SHA256SUMS` to check the supplied
files. The numerical experiments run independently of Lean.

import ProbabilityPowering.OracleIntersectionMixtureData

set_option autoImplicit false

/-! # The random-size mixed Poisson limit on the original IID oracle

This is an unconditional distributional limit. Its mixing law is the
independent Weibull product obtained from the actual normalized block sizes.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def uniformOracleIntersectionLaw (n k : ℕ) (hk : 0 < k) : ProbabilityMeasure ℕ :=
  ⟨(iidStream (uniformSource n)).map (uniformOracleIntersectionCard n k hk),
    Measure.isProbabilityMeasure_map (measurable_uniformOracleIntersectionCard n k hk).aemeasurable⟩

theorem uniformOracleIntersectionLaw_real_singleton (n k : ℕ) (hk : 0 < k) (j : ℕ) :
    (uniformOracleIntersectionLaw n k hk : Measure ℕ).real {j} =
      (iidStream (uniformSource n)).real {ω | uniformOracleIntersectionCard n k hk ω = j} := by
  change (((iidStream (uniformSource n)).map (uniformOracleIntersectionCard n k hk)) {j}).toReal = _
  rw [Measure.map_apply (measurable_uniformOracleIntersectionCard n k hk) (measurableSet_singleton j)]
  rfl

theorem tendsto_uniformOracleIntersectionMass (k : ℕ) (hk : 2 ≤ k) (j : ℕ) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | uniformOracleIntersectionCard n k (by omega) ω = j}) atTop
      (𝓝 ((powerIntersectionMixedLaw k : Measure ℕ).real {j})) := by
  have hweak : Tendsto (fun n => vectorPushforwardLaw k (iidStream (uniformSource n))
      (uniformOracleScaledSizes n k (by omega))
      (measurable_uniformOracleScaledSizes n k (by omega))) atTop
      (𝓝 (powerWeibullSizeVectorLaw k)) := by
    simpa only [uniformOracleScaledSizes_pushforward, powerWeibullSizeVectorLaw] using
      tendsto_uniformPowerSizeVectorLaw k k hk
  have hlocal : ∀ m ε, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂iidStream (uniformSource n),
      uniformOracleScaledSizes n k (by omega) ω ∈ positiveCompactBox k m →
      |uniformOracleIntersectionCardProbability n k k (by omega)
          (uniformOracleSizes n k (by omega) ω) j -
        boundedPoissonMassKernel k j (uniformOracleScaledSizes n k (by omega) ω)| ≤ ε := by
    intro m ε hε
    have h := uniformOracleIntersectionPoint_uniform_on_compact k hk
      (positiveCompactBox k m) (isCompact_positiveCompactBox k m)
      (positiveCompactBox_positive k m) j ε hε
    filter_upwards [h] with n hn
    have hpos := ae_nonnull_discrete_fiber (iidStream (uniformSource n))
      (uniformOracleSizes n k (by omega))
    simp only [uniformOracleSizes_fiber] at hpos
    filter_upwards [hpos] with ω hω
    intro hin
    have hh := hn (uniformOracleSizes n k (by omega) ω)
      (uniformOracleSizes_bounded n k (by omega) ω) hω hin
    rw [boundedPoissonMassKernel_of_nonneg _
      (uniformOracleScaledSizes_nonneg n k (by omega) ω) j]
    exact le_of_lt (by simpa only [Real.dist_eq] using hh)
  have h := tendsto_compact_kernel_mixture k (fun n => iidStream (uniformSource n))
    (fun n => uniformOracleScaledSizes n k (by omega))
    (fun n => measurable_uniformOracleScaledSizes n k (by omega))
    (fun n ω => uniformOracleIntersectionCardProbability n k k (by omega)
      (uniformOracleSizes n k (by omega) ω) j)
    (fun n => (measurable_of_countable (fun d : Fin k → ℕ =>
      uniformOracleIntersectionCardProbability n k k (by omega) d j)).comp
        (measurable_uniformOracleSizes n k (by omega)))
    (fun n ω => uniformOracle_conditional_point_unit n k (by omega)
      (uniformOracleSizes n k (by omega) ω) j)
    (powerWeibullSizeVectorLaw k) (powerWeibullSizeVectorLaw_positive k (by omega)) hweak
    (boundedPoissonMassKernel k j) (boundedPoissonMassKernel_unit k j) hlocal
  simpa only [uniformOracle_conditional_point_integral,
    ← powerIntersectionMixedLaw_real_singleton] using h

theorem tendsto_uniformOracleIntersectionLaw (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformOracleIntersectionLaw n k (by omega)) atTop
      (𝓝 (powerIntersectionMixedLaw k)) := by
  apply nat_probability_tendsto_of_singletons
  intro j
  simpa only [uniformOracleIntersectionLaw_real_singleton] using
    tendsto_uniformOracleIntersectionMass k hk j

theorem powerIntersectionMixedLaw_real_singleton_formula (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (powerIntersectionMixedLaw k : Measure ℕ).real {j} =
      ∫ x, Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ)
        ∂(powerWeibullSizeVectorLaw k : Measure (Fin k → ℝ)) := by
  rw [powerIntersectionMixedLaw_real_singleton]
  apply integral_congr_ae
  filter_upwards [powerWeibullSizeVectorLaw_positive k hk] with x hx
  exact boundedPoissonMassKernel_of_nonneg x (fun i => (hx i).le) j

def uniformPowerCoalescenceConstant (k : ℕ) : ℝ :=
  ∫ x, Real.exp (-(∏ i, x i)) ∂(powerWeibullSizeVectorLaw k : Measure (Fin k → ℝ))

theorem powerIntersectionMixedLaw_zero (k : ℕ) (hk : 0 < k) :
    (powerIntersectionMixedLaw k : Measure ℕ).real {0} = uniformPowerCoalescenceConstant k := by
  rw [powerIntersectionMixedLaw_real_singleton_formula k hk 0]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
    uniformPowerCoalescenceConstant]

theorem uniformPowerCoalescenceConstant_unit (k : ℕ) (hk : 0 < k) :
    0 ≤ uniformPowerCoalescenceConstant k ∧ uniformPowerCoalescenceConstant k ≤ 1 := by
  rw [← powerIntersectionMixedLaw_zero k hk]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem tendsto_uniformOracle_empty_intersection (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | uniformOracleIntersectionCard n k (by omega) ω = 0}) atTop
      (𝓝 (uniformPowerCoalescenceConstant k)) := by
  simpa only [powerIntersectionMixedLaw_zero k (by omega)] using
    tendsto_uniformOracleIntersectionMass k hk 0

end ProbabilityPowering

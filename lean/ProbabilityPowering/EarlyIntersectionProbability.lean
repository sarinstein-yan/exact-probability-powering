import ProbabilityPowering.OraclePrefixIntersection

set_option autoImplicit false

/-! # No small subset intersection before the critical number of maps -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

local instance earlyIntersectionMeasurable (n : ℕ) : MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem conditionalIntersectionSmallProbability_uniform_small
    (k m : ℕ) (hm : 0 < m) (hmk : m < k)
    (p : (n : ℕ) → Fin m → PMF (Finset (Fin (n + 1))))
    (hp : ∀ n i, SubsetExchangeable (p n i)) (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : Fin m → ℕ, (∀ i, d i ≤ n + 1) →
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d i} ≠ 0 →
      normalizedPrefixSizes n k d ∈ positiveCompactBox m B →
      conditionalIntersectionSmallProbability (p n) d ≤ ε := by
  filter_upwards [eventually_ge_atTop 1,
    uniformEarlyMean_eventually_large_on_box k m hm hmk B (max 2 (4 / ε))] with n hn hbound
  intro d hd hpos hin
  have hM := hbound d hin
  have hM2 : 2 ≤ subsetIntersectionMean (n + 1) d := (le_max_left _ _).trans hM
  have hMε : 4 / ε ≤ subsetIntersectionMean (n + 1) d := (le_max_right _ _).trans hM
  have hb := conditionalIntersectionSmallProbability_le hm
    (show 2 ≤ Fintype.card (Fin (n + 1)) by simp only [Fintype.card_fin]; omega)
    (p n) (hp n) d (by simpa only [Fintype.card_fin] using hd) hpos
    (by simpa only [Fintype.card_fin] using hM2)
  apply hb.trans
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ (show 0 < subsetIntersectionMean (n + 1) d by linarith)).mpr
  have h := (div_le_iff₀ hε).mp hMε
  nlinarith

theorem tendsto_uniformOraclePrefix_small (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) (hmk : m < k) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | uniformOraclePrefixCard n k m (by omega) ω ≤ 1}) atTop (𝓝 0) := by
  let p := fun n (i : Fin m) => uniformSetFeatureLaw (α := Fin (n + 1)) k (by omega) i
  have hweak : Tendsto (fun n => vectorPushforwardLaw m (iidStream (uniformSource n))
      (uniformOraclePrefixScaledSizes n k m (by omega))
      (measurable_uniformOraclePrefixScaledSizes n k m (by omega))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin m => powerWeibullLaw k))) := by
    simpa only [uniformOraclePrefixScaledSizes_pushforward] using tendsto_uniformPowerSizeVectorLaw k m hk
  have hlocal : ∀ B ε, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂iidStream (uniformSource n),
      uniformOraclePrefixScaledSizes n k m (by omega) ω ∈ positiveCompactBox m B →
      |conditionalIntersectionSmallProbability (p n) (uniformOraclePrefixSizes n k m (by omega) ω) -
        (0 : BoundedContinuousFunction (Fin m → ℝ) ℝ)
          (uniformOraclePrefixScaledSizes n k m (by omega) ω)| ≤ ε := by
    intro B ε hε
    have h := conditionalIntersectionSmallProbability_uniform_small k m hm hmk p
      (fun n i => uniformSetFeatureLaw_exchangeable k (by omega) i) B ε hε
    filter_upwards [h] with n hn
    have hpos := ae_nonnull_discrete_fiber (iidStream (uniformSource n))
      (uniformOraclePrefixSizes n k m (by omega))
    simp only [uniformOraclePrefixSizes_fiber, uniformOracle_set_size_probability_eq] at hpos
    filter_upwards [hpos] with ω hω
    intro hin
    simpa only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_zero,
      abs_of_nonneg (conditionalIntersectionSmallProbability_unit (p n) _).1] using
      hn (uniformOraclePrefixSizes n k m (by omega) ω)
        (uniformOraclePrefixSizes_bounded n k m (by omega) ω) hω hin
  have h := tendsto_compact_kernel_mixture m (fun n => iidStream (uniformSource n))
    (fun n => uniformOraclePrefixScaledSizes n k m (by omega))
    (fun n => measurable_uniformOraclePrefixScaledSizes n k m (by omega))
    (fun n ω => conditionalIntersectionSmallProbability (p n) (uniformOraclePrefixSizes n k m (by omega) ω))
    (fun n => (measurable_of_countable (conditionalIntersectionSmallProbability (p n))).comp
      (measurable_uniformOraclePrefixSizes n k m (by omega)))
    (fun n ω => conditionalIntersectionSmallProbability_unit (p n) _)
    (ProbabilityMeasure.pi (fun _ : Fin m => powerWeibullLaw k))
    (powerWeibull_prefix_positive k m (by omega)) hweak 0 (by intro x; simp) hlocal
  simpa only [p, uniformOraclePrefix_conditional_small_integral,
    BoundedContinuousFunction.coe_zero, Pi.zero_apply, integral_zero] using h

end ProbabilityPowering

import ProbabilityPowering.OraclePrefixIntersection

set_option autoImplicit false

/-! # Divergence in probability of the actual conditional intersection mean -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def uniformOraclePrefixMean (n k m : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : ℝ :=
  subsetIntersectionMean (n + 1) (uniformOraclePrefixSizes n k m hk ω)

theorem measurable_uniformOraclePrefixMean (n k m : ℕ) (hk : 0 < k) :
    Measurable (uniformOraclePrefixMean n k m hk) :=
  (measurable_of_countable (subsetIntersectionMean (n + 1))).comp
    (measurable_uniformOraclePrefixSizes n k m hk)

theorem uniformOraclePrefixMean_factor (n k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (ω : ℕ → Fin (n + 1)) :
    uniformOraclePrefixMean n k m hk ω =
      uniformEarlyMeanScale n k m * ∏ i, uniformOraclePrefixScaledSizes n k m hk ω i :=
  subsetIntersectionMean_normalized n k m hm _

/-- Every fixed upper threshold has asymptotically zero probability. -/
theorem uniformOraclePrefixMean_diverges_in_probability
    (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) (hmk : m < k) (C : ℝ) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | uniformOraclePrefixMean n k m (by omega) ω ≤ C}) atTop (𝓝 0) := by
  let E := fun n => {ω : ℕ → Fin (n + 1) | uniformOraclePrefixMean n k m (by omega) ω ≤ C}
  let q := fun n => (E n).indicator (fun _ => (1 : ℝ))
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le (measurable_uniformOraclePrefixMean n k m (by omega)) measurable_const
  have hq (n : ℕ) : Measurable (q n) := measurable_const.indicator (hE n)
  have hqu (n : ℕ) (ω : ℕ → Fin (n + 1)) : 0 ≤ q n ω ∧ q n ω ≤ 1 := by
    dsimp only [q, Set.indicator]
    split_ifs <;> norm_num
  have hweak : Tendsto (fun n => vectorPushforwardLaw m (iidStream (uniformSource n))
      (uniformOraclePrefixScaledSizes n k m (by omega))
      (measurable_uniformOraclePrefixScaledSizes n k m (by omega))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin m => powerWeibullLaw k))) := by
    simpa only [uniformOraclePrefixScaledSizes_pushforward] using tendsto_uniformPowerSizeVectorLaw k m hk
  have hlocal : ∀ B ε, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂iidStream (uniformSource n),
      uniformOraclePrefixScaledSizes n k m (by omega) ω ∈ positiveCompactBox m B →
      |q n ω - (0 : BoundedContinuousFunction (Fin m → ℝ) ℝ)
        (uniformOraclePrefixScaledSizes n k m (by omega) ω)| ≤ ε := by
    intro B ε hε
    filter_upwards [uniformEarlyMean_eventually_large_on_box k m hm hmk B (C + 1)] with n hn
    apply Eventually.of_forall
    intro ω hin
    have hb := hn (uniformOraclePrefixSizes n k m (by omega) ω) hin
    have hout : ω ∉ E n := by
      change ¬ subsetIntersectionMean (n + 1) (uniformOraclePrefixSizes n k m (by omega) ω) ≤ C
      linarith
    change |(E n).indicator (fun _ => (1 : ℝ)) ω - _| ≤ ε
    rw [Set.indicator_of_notMem hout]
    simpa only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_zero, abs_zero] using hε.le
  have h := tendsto_compact_kernel_mixture m (fun n => iidStream (uniformSource n))
    (fun n => uniformOraclePrefixScaledSizes n k m (by omega))
    (fun n => measurable_uniformOraclePrefixScaledSizes n k m (by omega)) q hq hqu
    (ProbabilityMeasure.pi (fun _ : Fin m => powerWeibullLaw k))
    (powerWeibull_prefix_positive k m (by omega)) hweak 0 (by intro x; simp) hlocal
  have he (n : ℕ) : (∫ ω, q n ω ∂iidStream (uniformSource n)) =
      (iidStream (uniformSource n)).real (E n) := by
    change (∫ ω, (E n).indicator (fun _ => (1 : ℝ)) ω ∂iidStream (uniformSource n)) = _
    rw [integral_indicator_const (1 : ℝ) (hE n)]
    simp only [smul_eq_mul, mul_one]
  simpa only [he, E, BoundedContinuousFunction.coe_zero, Pi.zero_apply, integral_zero] using h

end ProbabilityPowering

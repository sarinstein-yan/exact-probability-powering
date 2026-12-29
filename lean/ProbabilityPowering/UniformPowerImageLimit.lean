import ProbabilityPowering.UniformImageDiscrepancy
import ProbabilityPowering.OracleIntersectionMixedLimit
import ProbabilityPowering.UniformTwoBlockSingleton

set_option autoImplicit false

/-! # The actual critical image law and singleton-image probability -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem uniformOracle_image_mass_error (n k : ℕ) (hk : 2 ≤ k) (j : ℕ) :
    |(iidStream (uniformSource n)).real
        {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 = j} -
      (iidStream (uniformSource n)).real
        {ω | uniformOracleIntersectionCard n k (by omega) ω = j}| ≤
      ((k - 1 : ℕ) : ℝ) * uniformPowerExemptMass n k (by omega) := by
  refine (measureReal_difference_le_exception (iidStream (uniformSource n)) _ _
    {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 ≠
      uniformOracleIntersectionCard n k (by omega) ω} ?_).trans
        (uniformOracle_image_discrepancy_probability_le n k hk)
  intro ω hω
  simp only [Set.mem_setOf_eq, not_not] at hω ⊢
  rw [hω]

theorem tendsto_uniformOracle_critical_image_mass (k : ℕ) (hk : 2 ≤ k) (j : ℕ) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 = j})
      atTop (𝓝 ((powerIntersectionMixedLaw k : Measure ℕ).real {j})) := by
  have herr : Tendsto (fun n => (iidStream (uniformSource n)).real
        {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 = j} -
      (iidStream (uniformSource n)).real
        {ω | uniformOracleIntersectionCard n k (by omega) ω = j}) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hb := (tendsto_uniformPowerExemptMass k hk).const_mul ((k - 1 : ℕ) : ℝ)
    simp only [mul_zero] at hb
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (uniformOracle_image_mass_error n k hk j) hn
  simpa only [sub_add_cancel, zero_add] using
    herr.add (tendsto_uniformOracleIntersectionMass k hk j)

local instance criticalImageFinsetMeasurable (n : ℕ) : MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem measurable_uniformOracleCriticalImageExcess (n k : ℕ) (hk : 0 < k) :
    Measurable (fun ω : ℕ → Fin (n + 1) =>
      (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card - 1) :=
  (measurable_of_countable (fun S : Finset (Fin (n + 1)) => S.card - 1)).comp
    ((measurable_forwardBlockImage (k - 1)).comp (measurable_decodedBlocks hk))

def uniformOracleCriticalImageExcessLaw (n k : ℕ) (hk : 0 < k) : ProbabilityMeasure ℕ :=
  ⟨(iidStream (uniformSource n)).map (fun ω =>
      (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card - 1),
    Measure.isProbabilityMeasure_map (measurable_uniformOracleCriticalImageExcess n k hk).aemeasurable⟩

theorem uniformOracleCriticalImageExcessLaw_mass (n k : ℕ) (hk : 0 < k) (j : ℕ) :
    (uniformOracleCriticalImageExcessLaw n k hk : Measure ℕ).real {j} =
      (iidStream (uniformSource n)).real
        {ω | (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card - 1 = j} := by
  change ((iidStream (uniformSource n)).map (fun ω =>
    (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card - 1) {j}).toReal = _
  rw [Measure.map_apply (measurable_uniformOracleCriticalImageExcess n k hk)
    (measurableSet_singleton j)]
  rfl

theorem tendsto_uniformOracleCriticalImageExcessLaw (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformOracleCriticalImageExcessLaw n k (by omega)) atTop
      (𝓝 (powerIntersectionMixedLaw k)) := by
  apply nat_probability_tendsto_of_singletons
  intro j
  simpa only [uniformOracleCriticalImageExcessLaw_mass] using
    tendsto_uniformOracle_critical_image_mass k hk j

theorem tendsto_uniformOracle_critical_singleton (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card = 1})
      atTop (𝓝 (uniformPowerCoalescenceConstant k)) := by
  have he (n : ℕ) : {ω : ℕ → Fin (n + 1) |
      (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card = 1} =
      {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 = 0} := by
    ext ω
    have hp := Finset.card_pos.mpr (forwardBlockImage_nonempty (decodedBlocks k (by omega) ω) (k - 1))
    simp only [Set.mem_setOf_eq]
    omega
  simp_rw [he]
  simpa only [powerIntersectionMixedLaw_zero k (by omega)] using
    tendsto_uniformOracle_critical_image_mass k hk 0

end ProbabilityPowering

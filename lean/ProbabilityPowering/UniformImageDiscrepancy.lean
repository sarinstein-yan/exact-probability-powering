import ProbabilityPowering.FreshUniformExemption
import ProbabilityPowering.IntersectionImageBridge

set_option autoImplicit false

/-! # Finite-population error bound between image excess and the critical intersection -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem uniform_oldWinners_exempt_probability_le (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | ∃ j < m, (σ (j + 1)).winner ∈ (σ (m + 1)).toCollisionMap.exempt} ≤
        (m : ℝ≥0∞) * ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  let μ := iidStream (collisionBlockLaw (uniformSource n) k hk)
  let E := fun j => {σ : ℕ → CollisionBlock (Fin (n + 1)) k |
    (σ (j + 1)).winner ∈ (σ (m + 1)).toCollisionMap.exempt}
  have he : {σ : ℕ → CollisionBlock (Fin (n + 1)) k |
      ∃ j < m, (σ (j + 1)).winner ∈ (σ (m + 1)).toCollisionMap.exempt} =
      ⋃ j ∈ Finset.range m, E j := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, E]
    simp only [exists_prop]
  rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.range m, μ (E j) := measure_biUnion_finset_le _ _
    _ = ∑ _j ∈ Finset.range m, ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact uniform_pastWinner_exempt_probability n k hk (j + 1) (m + 1)
        (by have h := Finset.mem_range.mp hj; omega)
    _ = _ := by simp

theorem uniform_forward_discrepancy_probability_le (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | (forwardBlockImage σ (m + 1)).card - 1 ≠ (blockSurvivors σ (m + 1)).card} ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  let μ := iidStream (collisionBlockLaw (uniformSource n) k hk)
  let E := {σ : ℕ → CollisionBlock (Fin (n + 1)) k |
    ∃ j < m, (σ (j + 1)).winner ∈ (σ (m + 1)).toCollisionMap.exempt}
  let F := {σ : ℕ → CollisionBlock (Fin (n + 1)) k |
    forwardBlockImage σ m ⊆ (σ (m + 1)).toCollisionMap.exempt}
  calc
    _ ≤ μ (E ∪ F) := measure_mono (fun σ hσ =>
      forwardBlockImage_discrepancy_implies_exception σ m hσ)
    _ ≤ μ E + μ F := measure_union_le _ _
    _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (uniformPowerExemptMass n k hk) +
        ENNReal.ofReal (uniformPowerExemptMass n k hk) := add_le_add
      (uniform_oldWinners_exempt_probability_le n k hk m)
      (uniform_forward_subset_exempt_probability_le n k hk m)
    _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem uniform_oracle_forward_discrepancy_probability_le (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    iidStream (uniformSource n)
      {ω | (forwardBlockImage (decodedBlocks k hk ω) (m + 1)).card - 1 ≠
        (blockSurvivors (decodedBlocks k hk ω) (m + 1)).card} ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  have h := uniform_forward_discrepancy_probability_le n k hk m
  rw [← decodedBlocks_law (uniformSource n) hk,
    Measure.map_apply (measurable_decodedBlocks hk) (measurableSet_forwardImage_discrepancy (m + 1))] at h
  exact h

theorem uniformOracle_image_discrepancy_probability_le (n k : ℕ) (hk : 2 ≤ k) :
    (iidStream (uniformSource n)).real
      {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 ≠
        uniformOracleIntersectionCard n k (by omega) ω} ≤
        ((k - 1 : ℕ) : ℝ) * uniformPowerExemptMass n k (by omega) := by
  have h := uniform_oracle_forward_discrepancy_probability_le n k (by omega) (k - 2)
  have he : k - 2 + 1 = k - 1 := by omega
  rw [he] at h
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h
  simpa only [Measure.real, uniformOracleIntersectionCard_eq_blockSurvivors,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (uniformPowerExemptMass_nonneg n k (by omega))] using ht

theorem tendsto_uniformOracle_image_discrepancy (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | (forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 ≠
        uniformOracleIntersectionCard n k (by omega) ω}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => uniformOracle_image_discrepancy_probability_le n k hk)
  simpa only [mul_zero] using (tendsto_uniformPowerExemptMass k hk).const_mul ((k - 1 : ℕ) : ℝ)

end ProbabilityPowering

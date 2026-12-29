import ProbabilityPowering.ForwardBlocks

set_option autoImplicit false

/-! # The distribution-dependent image bound in the paper

The mean excess is at most k - 2 + k^k.  The paper's display also
contains the sharper intermediate term mu_k^k S_k.  Both inequalities
below refer to the actual collision blocks and oracle.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α] {k : ℕ}

theorem forwardBlockImage_mean_le_power_sum (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ σ, (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k (by omega))) ≤
      ((k - 2 : ℕ) : ℝ≥0∞) + meanBlockLength p k (by omega) ^ k * powerSum p k := by
  have hk0 : 0 < k := by omega
  calc
    (∫⁻ σ, (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
        ∂iidStream (collisionBlockLaw p k hk0)) ≤
        ∫⁻ σ, ((k - 2 : ℕ) : ℝ≥0∞) + ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
          ∂iidStream (collisionBlockLaw p k hk0) := by
      apply lintegral_mono
      intro σ
      have hd := forwardBlockImage_excess_le σ (k - 1) (by omega)
      have hd' : (forwardBlockImage σ (k - 1)).card - 1 ≤
          k - 2 + (blockSeenIntersection σ (k - 1)).card := by omega
      change (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞) ≤
        ((k - 2 : ℕ) : ℝ≥0∞) + ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
      exact_mod_cast hd'
    _ = ((k - 2 : ℕ) : ℝ≥0∞) +
        ∫⁻ σ, ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
          ∂iidStream (collisionBlockLaw p k hk0) := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := by
      have h := blockSeenIntersection_mean_le p hk0 (k - 1)
      rw [show k - 1 + 1 = k by omega] at h
      exact add_le_add le_rfl h

theorem oracle_forwardBlockImage_power_sum_chain (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, (((forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream p) ≤
        ((k - 2 : ℕ) : ℝ≥0∞) + meanBlockLength p k (by omega) ^ k * powerSum p k ∧
    ((k - 2 : ℕ) : ℝ≥0∞) + meanBlockLength p k (by omega) ^ k * powerSum p k ≤
        ((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k := by
  constructor
  · have h := forwardBlockImage_mean_le_power_sum p hk
    rw [← decodedBlocks_law p (by omega),
      lintegral_map (measurable_forwardBlockImage_excess (k - 1))
        (measurable_decodedBlocks (by omega))] at h
    exact h
  · exact add_le_add le_rfl (meanBlockLength_power_sum_le (k := k) p (by omega))

end ProbabilityPowering

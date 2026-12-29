import ProbabilityPowering.BackwardTail
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-! # Tail summation and the explicit uniform bound on the actual number of maps -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

def coalescenceConstant (k : ℕ) : ℝ :=
  (k : ℝ) + (((k - 2 : ℕ) : ℝ) + (k : ℝ) ^ k) / pairContractionDelta k

theorem coalescenceConstant_pos {k : ℕ} (hk : 0 < k) : 0 < coalescenceConstant k := by
  apply add_pos_of_pos_of_nonneg (by exact_mod_cast hk)
  exact div_nonneg (by positivity) (pairContractionDelta_pos hk).le

theorem one_sub_ofReal_pairContractionRho {k : ℕ} (hk : 0 < k) :
    1 - ENNReal.ofReal (pairContractionRho k) = ENNReal.ofReal (pairContractionDelta k) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (pairContractionRho_nonneg hk)]
  congr 1
  simp [pairContractionRho]

theorem ofReal_coalescenceConstant {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal (coalescenceConstant k) =
      (k : ℝ≥0∞) + (((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) /
        ENNReal.ofReal (pairContractionDelta k) := by
  rw [coalescenceConstant, ENNReal.ofReal_add (Nat.cast_nonneg k)
    (div_nonneg (by positivity) (pairContractionDelta_pos hk).le),
    ENNReal.ofReal_div_of_pos (pairContractionDelta_pos hk),
    ENNReal.ofReal_add (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg k) k),
    ENNReal.ofReal_pow (Nat.cast_nonneg k) k]
  simp only [ENNReal.ofReal_natCast]

variable {α : Type*} [DecidableEq α] [Countable α] {k : ℕ}

theorem meanMapCount_eq_tsum_tail (p : PMF α) (hk : 0 < k) :
    meanMapCount p k hk =
      ∑' n : ℕ, iidStream (collisionBlockLaw p k hk) {σ | n < cftpTime σ} := by
  rw [meanMapCount]
  simp_rw [← tsum_requestIndicator cftpTime]
  rw [lintegral_tsum (fun n => (measurable_requestIndicator
    (cftpTime_isStoppingTime (α := α) (k := k)) n).aemeasurable)]
  apply tsum_congr
  intro n
  have he : requestIndicator (cftpTime (α := α) (k := k)) n =
      ({σ : ℕ → CollisionBlock α k | n < cftpTime σ}).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext σ
    simp [requestIndicator, Set.indicator]
  rw [he, lintegral_indicator_const (measurableSet_cftpTime_tail n) 1, one_mul]

theorem meanMapCount_le_of_tail (p : PMF α) (hk : 0 < k) (m : ℕ) (f : ℕ → ℝ≥0∞)
    (hf : ∀ l : ℕ, iidStream (collisionBlockLaw p k hk) {σ | (m + l : ℕ) < cftpTime σ} ≤ f l) :
    meanMapCount p k hk ≤ (m : ℝ≥0∞) + ∑' l, f l := by
  let g := fun n : ℕ => iidStream (collisionBlockLaw p k hk) {σ | n < cftpTime σ}
  have he := (ENNReal.summable (f := fun n => g (n + m))).sum_add_tsum_nat_add'
  rw [meanMapCount_eq_tsum_tail]
  change (∑' n, g n) ≤ _
  rw [← he]
  apply add_le_add
  · calc
      (∑ n ∈ Finset.range m, g n) ≤ ∑ _n ∈ Finset.range m, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum (fun _ _ => prob_le_one)
      _ = _ := by simp
  · exact ENNReal.tsum_le_tsum (fun l => by simpa [g, Nat.add_comm] using hf l)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem meanMapCount_le_capped_series (p : PMF α) (hk : 2 ≤ k) :
    meanMapCount p k (by omega) ≤ (k : ℝ≥0∞) +
      ∑' l : ℕ, min 1 ((((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) *
        ENNReal.ofReal (pairContractionRho k) ^ l) :=
  meanMapCount_le_of_tail p (by omega) k _ (cftpTime_geometric_tail p hk)

theorem meanMapCount_le_coalescenceConstant (p : PMF α) (hk : 2 ≤ k) :
    meanMapCount p k (by omega) ≤ ENNReal.ofReal (coalescenceConstant k) := by
  apply (meanMapCount_le_capped_series p hk).trans
  calc
    (k : ℝ≥0∞) + ∑' l : ℕ, min 1
        ((((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) * ENNReal.ofReal (pairContractionRho k) ^ l) ≤
        (k : ℝ≥0∞) + ∑' l : ℕ,
          (((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) * ENNReal.ofReal (pairContractionRho k) ^ l :=
      add_le_add le_rfl (ENNReal.tsum_le_tsum (fun _ => min_le_right _ _))
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        one_sub_ofReal_pairContractionRho (by omega), ofReal_coalescenceConstant (by omega),
        div_eq_mul_inv]

theorem meanMapCount_ne_top (p : PMF α) (hk : 2 ≤ k) : meanMapCount p k (by omega) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (meanMapCount_le_coalescenceConstant p hk)

theorem cftpTime_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun σ : ℕ → CollisionBlock α k => (ENat.toENNReal (cftpTime σ)).toReal)
      (iidStream (collisionBlockLaw p k (by omega))) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal cftpTime_isStoppingTime).aemeasurable
    (meanMapCount_ne_top p hk)

theorem oracle_meanMapCount_le (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k (by omega) ω)) ∂iidStream p) ≤
      ENNReal.ofReal (coalescenceConstant k) := by
  rw [← meanMapCount_eq_decodedTime]
  exact meanMapCount_le_coalescenceConstant p hk

theorem oracle_cftpTime_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun ω : ℕ → α => (ENat.toENNReal (cftpTime (decodedBlocks k (by omega) ω))).toReal)
      (iidStream p) := by
  apply integrable_toReal_of_lintegral_ne_top
    ((measurable_stoppingTimeENNReal cftpTime_isStoppingTime).comp
      (measurable_decodedBlocks (by omega))).aemeasurable
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (oracle_meanMapCount_le p hk)

end ProbabilityPowering

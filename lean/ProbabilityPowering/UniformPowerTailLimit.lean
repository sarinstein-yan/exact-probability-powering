import ProbabilityPowering.UniformPowerContraction
import ProbabilityPowering.UniformPowerMapBasics

set_option autoImplicit false

/-! # Vanishing full expectation tail after the critical number of maps -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def uniformPowerTailRemainder (n k : ℕ) (hk : 0 < k) : ℝ :=
  (∑' l : ℕ, uniformPowerMapTail n k hk (k + 1 + l)).toReal

theorem uniformPowerTail_remainder_ne_top (n k : ℕ) (hk : 2 ≤ k) :
    (∑' l : ℕ, uniformPowerMapTail n k (by omega) (k + 1 + l)) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (meanMapCount_ne_top (uniformSource n) hk)
  rw [← uniformPowerMapTail_tsum]
  exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => Nat.add_left_cancel h) _

theorem uniformPowerTailRemainder_nonneg (n k : ℕ) (hk : 0 < k) :
    0 ≤ uniformPowerTailRemainder n k hk := ENNReal.toReal_nonneg

theorem uniformPowerTailRemainder_eq_real_tsum (n k : ℕ) (hk : 0 < k) :
    uniformPowerTailRemainder n k hk =
      ∑' l : ℕ, (uniformPowerMapTail n k hk (k + 1 + l)).toReal :=
  ENNReal.tsum_toReal_eq (fun l => uniformPowerMapTail_ne_top n k hk (k + 1 + l))

theorem summable_uniformPowerMapTail_late (n k : ℕ) (hk : 2 ≤ k) :
    Summable (fun l : ℕ => (uniformPowerMapTail n k (by omega) (k + 1 + l)).toReal) :=
  ENNReal.summable_toReal (uniformPowerTail_remainder_ne_top n k hk)

theorem uniformPowerTail_remainder_bound (n k : ℕ) (hk : 2 ≤ k) :
    (∑' l : ℕ, uniformPowerMapTail n k (by omega) (k + 1 + l)) ≤
      (uniformPowerImageBound k : ℝ≥0∞) * ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) *
        (1 - ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)))⁻¹ := by
  calc
    _ ≤ ∑' l : ℕ, (uniformPowerImageBound k : ℝ≥0∞) *
        ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) ^ (l + 1) := by
      apply ENNReal.tsum_le_tsum
      intro l
      rw [uniformPowerMapTail_eq_blocks]
      simpa only [show k + 1 + l = k + (l + 1) by omega] using uniformPower_cftpTime_tail n k hk (l + 1)
    _ = _ := by
      simp_rw [pow_succ, show ∀ a : ℝ≥0∞,
        (uniformPowerImageBound k : ℝ≥0∞) * (a * ENNReal.ofReal (uniformPowerPairSurvival n k (by omega))) =
          ((uniformPowerImageBound k : ℝ≥0∞) * ENNReal.ofReal (uniformPowerPairSurvival n k (by omega))) * a
        by intro a; ring]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem uniformPowerTailRemainder_le (n k : ℕ) (hk : 2 ≤ k) :
    uniformPowerTailRemainder n k (by omega) ≤
      (uniformPowerImageBound k : ℝ) * uniformPowerPairSurvival n k (by omega) /
        (1 - uniformPowerPairSurvival n k (by omega)) := by
  have hn := uniformPowerPairSurvival_lt_one n k (by omega)
  have he : 1 - ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) =
      ENNReal.ofReal (1 - uniformPowerPairSurvival n k (by omega)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (uniformPowerPairSurvival_nonneg n k (by omega))]
  have hz : ENNReal.ofReal (1 - uniformPowerPairSurvival n k (by omega)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hn))
  have h := uniformPowerTail_remainder_bound n k hk
  rw [he] at h
  have hf : (uniformPowerImageBound k : ℝ≥0∞) * ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) *
      (ENNReal.ofReal (1 - uniformPowerPairSurvival n k (by omega)))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hz)
  have hreal := ENNReal.toReal_mono hf h
  simpa only [uniformPowerTailRemainder, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (uniformPowerPairSurvival_nonneg n k (by omega)),
    ENNReal.toReal_ofReal (sub_pos.mpr hn).le, div_eq_mul_inv] using hreal

theorem tendsto_uniformPowerTailRemainder (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerTailRemainder n k (by omega)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => (uniformPowerImageBound k : ℝ) *
      uniformPowerPairSurvival n k (by omega) / (1 - uniformPowerPairSurvival n k (by omega)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero, zero_div] using
      (tendsto_const_nhds.mul (tendsto_uniformPowerPairSurvival k hk)).div
        (tendsto_const_nhds.sub (tendsto_uniformPowerPairSurvival k hk)) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  exact squeeze_zero (fun n => uniformPowerTailRemainder_nonneg n k (by omega))
    (fun n => uniformPowerTailRemainder_le n k hk) hb

theorem uniformPowerMapTail_next_le_remainder (n k : ℕ) (hk : 2 ≤ k) :
    (uniformPowerMapTail n k (by omega) (k + 1)).toReal ≤ uniformPowerTailRemainder n k (by omega) := by
  apply ENNReal.toReal_mono (uniformPowerTail_remainder_ne_top n k hk)
  simpa only [Nat.add_zero] using ENNReal.le_tsum
    (f := fun l : ℕ => uniformPowerMapTail n k (by omega) (k + 1 + l)) 0

theorem tendsto_uniformPowerMapCDF_next (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMapCDF n k (by omega) (k + 1)) atTop (𝓝 (1 : ℝ)) := by
  have ht : Tendsto (fun n => (uniformPowerMapTail n k (by omega) (k + 1)).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => uniformPowerMapTail_next_le_remainder n k hk)
      (tendsto_uniformPowerTailRemainder k hk)
  simpa only [uniformPowerMapCDF_eq_one_sub_tail, sub_zero] using tendsto_const_nhds.sub ht

end ProbabilityPowering

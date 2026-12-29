import ProbabilityPowering.UniformMapTail
import ProbabilityPowering.UniformMapCountBasics

set_option autoImplicit false

/-! # The expected tail beyond three maps tends to zero -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def uniformMapTailRemainder (n : ℕ) : ℝ :=
  (∑' l : ℕ, uniformMapTail n (3 + l)).toReal

theorem uniformMapTail_remainder_ne_top (n : ℕ) :
    (∑' l : ℕ, uniformMapTail n (3 + l)) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (meanMapCount_ne_top (uniformSource n) (by decide : 2 ≤ 2))
  rw [← uniformMapTail_tsum]
  exact ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => Nat.add_left_cancel h) _

theorem uniformMapTailRemainder_nonneg (n : ℕ) : 0 ≤ uniformMapTailRemainder n :=
  ENNReal.toReal_nonneg

theorem uniformMapTail_remainder_bound (n : ℕ) :
    (∑' l : ℕ, uniformMapTail n (3 + l)) ≤
      4 * ENNReal.ofReal (uniformPairBound n) * (1 - ENNReal.ofReal (uniformPairBound n))⁻¹ := by
  calc
    _ ≤ ∑' l : ℕ, 4 * ENNReal.ofReal (uniformPairBound n) ^ (l + 1) := by
      apply ENNReal.tsum_le_tsum
      intro l
      rw [uniformMapTail_eq_blocks]
      simpa only [show 3 + l = 2 + (l + 1) by omega] using uniform_cftpTime_tail n (l + 1)
    _ = _ := by
      simp_rw [pow_succ, show ∀ a : ℝ≥0∞, 4 * (a * ENNReal.ofReal (uniformPairBound n)) =
        (4 * ENNReal.ofReal (uniformPairBound n)) * a by intro a; ring]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem uniformMapTailRemainder_le (n : ℕ) (hn : uniformPairBound n < 1) :
    uniformMapTailRemainder n ≤ 4 * uniformPairBound n / (1 - uniformPairBound n) := by
  have he : 1 - ENNReal.ofReal (uniformPairBound n) =
      ENNReal.ofReal (1 - uniformPairBound n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (uniformPairBound_nonneg n)]
  have hz : ENNReal.ofReal (1 - uniformPairBound n) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hn))
  have h := uniformMapTail_remainder_bound n
  rw [he] at h
  have hf : 4 * ENNReal.ofReal (uniformPairBound n) *
      (ENNReal.ofReal (1 - uniformPairBound n))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hz)
  have hreal := ENNReal.toReal_mono hf h
  simpa only [uniformMapTailRemainder, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (uniformPairBound_nonneg n),
    ENNReal.toReal_ofReal (sub_pos.mpr hn).le, div_eq_mul_inv] using hreal

theorem tendsto_uniformMapTailRemainder :
    Tendsto uniformMapTailRemainder atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 4 * uniformPairBound n / (1 - uniformPairBound n))
      atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero, zero_div] using
      (tendsto_const_nhds.mul tendsto_uniformPairBound).div
        (tendsto_const_nhds.sub tendsto_uniformPairBound) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  apply squeeze_zero' (Eventually.of_forall uniformMapTailRemainder_nonneg) _ hb
  filter_upwards [tendsto_uniformPairBound.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn
  exact uniformMapTailRemainder_le n hn

theorem uniformMapTail_three_le_remainder (n : ℕ) :
    (uniformMapTail n 3).toReal ≤ uniformMapTailRemainder n := by
  apply ENNReal.toReal_mono (uniformMapTail_remainder_ne_top n)
  simpa only [Nat.add_zero] using ENNReal.le_tsum (f := fun l : ℕ => uniformMapTail n (3 + l)) 0

theorem tendsto_uniformMapCDF_three :
    Tendsto (fun n => uniformMapCDF n 3) atTop (𝓝 (1 : ℝ)) := by
  have ht : Tendsto (fun n => (uniformMapTail n 3).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) uniformMapTail_three_le_remainder
      tendsto_uniformMapTailRemainder
  simpa only [uniformMapCDF_eq_one_sub_tail, sub_zero] using tendsto_const_nhds.sub ht

end ProbabilityPowering

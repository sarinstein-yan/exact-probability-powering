import ProbabilityPowering.GammaChernoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-! # Exact constants in the simultaneous-growth obstruction -/

noncomputable section
namespace ProbabilityPowering
open scoped Classical

def jointGrowthA : ℝ := 3 / 8
def jointGrowthC : ℝ := 9 / 25
def jointGrowthGamma : ℝ := Real.log (8 / 3) - 1 / 4
def jointGrowthBeta : ℝ := 197 / 200 - Real.log (8 / 3)
def jointGrowthEta : ℝ := Real.log 3 - 9 / 25
def jointGrowthBase : ℝ := (8 / 3) * Real.exp (-1 / 4)

theorem jointGrowth_exp_partial_strict :
    (8 / 3 : ℝ) < ∑ r ∈ Finset.range 5, (197 / 200 : ℝ) ^ r / (r.factorial : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem jointGrowthBeta_pos : 0 < jointGrowthBeta := by
  apply sub_pos.mpr
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 8 / 3)).mpr
  exact jointGrowth_exp_partial_strict.trans_le
    (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 197 / 200) 5)

theorem log_nine_eighths_gt : (15 / 128 : ℝ) < Real.log (9 / 8) := by
  have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1 / 8)
  norm_num at h
  linarith

theorem log_four_thirds_gt : (1 / 4 : ℝ) < Real.log (4 / 3) := by
  have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  norm_num at h
  linarith

theorem jointGrowthGamma_gt_log_two : Real.log 2 < jointGrowthGamma := by
  have he : Real.log (8 / 3) = Real.log 2 + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    norm_num
  unfold jointGrowthGamma
  rw [he]
  linarith [log_four_thirds_gt]

theorem jointGrowthGamma_pos : 0 < jointGrowthGamma :=
  (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans jointGrowthGamma_gt_log_two

theorem jointGrowthEta_gt_gamma : jointGrowthGamma < jointGrowthEta := by
  have he : Real.log 3 - Real.log (8 / 3) = Real.log (9 / 8) := by
    rw [← Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (8 / 3 : ℝ) ≠ 0)]
    norm_num
  unfold jointGrowthGamma jointGrowthEta
  linarith [log_nine_eighths_gt]

theorem jointGrowthBase_eq_exp : jointGrowthBase = Real.exp jointGrowthGamma := by
  unfold jointGrowthBase jointGrowthGamma
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 8 / 3)]
  norm_num

theorem jointGrowthBase_gt_two : 2 < jointGrowthBase := by
  rw [jointGrowthBase_eq_exp]
  exact (Real.exp_log (by norm_num : (0 : ℝ) < 2)) ▸
    Real.exp_lt_exp.mpr jointGrowthGamma_gt_log_two

theorem jointGrowthBeta_eq_rate : jointGrowthBeta = jointGrowthC - gammaRateFunction jointGrowthA := by
  have hl : Real.log (3 / 8) = -Real.log (8 / 3) := by
    rw [← Real.log_inv]
    norm_num
  unfold jointGrowthBeta jointGrowthC gammaRateFunction jointGrowthA
  rw [hl]
  ring

theorem jointGrowthGamma_eq_rate : jointGrowthGamma = Real.log 2 + gammaRateFunction (3 / 4) := by
  have hl : Real.log 2 - Real.log (3 / 4) = Real.log (8 / 3) := by
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    norm_num
  unfold jointGrowthGamma gammaRateFunction
  linarith

end ProbabilityPowering

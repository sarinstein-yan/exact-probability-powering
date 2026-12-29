import ProbabilityPowering.BinaryCostComparison
import ProbabilityPowering.BinaryCollisionFinite

set_option autoImplicit false

/-! # Exact fair binary observation costs

These statements concern the actual charged oracle costs, and include all
failed trials or nonconstant maps. All numbers are exact rational values.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory
open scoped ENNReal Classical

theorem meanGroupTrialLength_eq_lintegral {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (k : ℕ) (hk : 2 ≤ k) :
    meanGroupTrialLength p k =
      (∫⁻ ω, (groupTrialCalls k ω : ℝ≥0∞) ∂iidStream p).toReal := by
  rw [iidStream_groupTrialCalls_mean p hk,
    ENNReal.toReal_add (by norm_num) (ENNReal.sum_ne_top.mpr
      (fun j _ => powerSum_ne_top p (by omega))),
    ENNReal.toReal_sum (fun j _ => powerSum_ne_top p (by omega))]
  rfl

theorem fairBinary_meanCollisionTime_two :
    meanCollisionTime (uniformSource 1) 2 = (5 / 2 : ℝ) := by
  rw [fairBinary_meanCollisionTime_finite 2 (by decide)]
  norm_num [Finset.sum_range_succ, fairBinaryCompletionWeight]

theorem fairBinary_meanCollisionTime_three :
    meanCollisionTime (uniformSource 1) 3 = (33 / 8 : ℝ) := by
  rw [fairBinary_meanCollisionTime_finite 3 (by decide)]
  norm_num [Finset.sum_range_succ, fairBinaryCompletionWeight]

theorem fairBinary_meanCollisionTime_four :
    meanCollisionTime (uniformSource 1) 4 = (93 / 16 : ℝ) := by
  rw [fairBinary_meanCollisionTime_finite 4 (by decide)]
  norm_num [Finset.sum_range_succ, fairBinaryCompletionWeight]

theorem fairBinary_meanOracleCost_two :
    meanOracleCost (uniformSource 1) 2 = 5 := by
  rw [fairBinary_meanOracleCost 2 (by decide), fairBinary_meanCollisionTime_two]
  norm_num

theorem fairBinary_meanOracleCost_three :
    meanOracleCost (uniformSource 1) 3 = (33 / 2 : ℝ) := by
  rw [fairBinary_meanOracleCost 3 (by decide), fairBinary_meanCollisionTime_three]
  norm_num

theorem fairBinary_meanOracleCost_four :
    meanOracleCost (uniformSource 1) 4 = (93 / 2 : ℝ) := by
  rw [fairBinary_meanOracleCost 4 (by decide), fairBinary_meanCollisionTime_four]
  norm_num

theorem fairBinary_meanGroupOracleCost_two :
    meanGroupOracleCost (uniformSource 1) 2 (by decide) = 4 := by
  rw [meanGroupOracleCost_uniform_square]
  norm_num

theorem fairBinary_meanGroupOracleCost_three :
    meanGroupOracleCost (uniformSource 1) 3 (by decide) = 10 := by
  rw [meanGroupOracleCost_formula (uniformSource 1) (by decide : 2 ≤ 3)]
  norm_num [Finset.sum_range_succ, uniformSource_power_sum]

theorem fairBinary_meanGroupOracleCost_four :
    meanGroupOracleCost (uniformSource 1) 4 (by decide) = 22 := by
  rw [meanGroupOracleCost_formula (uniformSource 1) (by decide : 2 ≤ 4)]
  norm_num [Finset.sum_range_succ, uniformSource_power_sum]

end ProbabilityPowering

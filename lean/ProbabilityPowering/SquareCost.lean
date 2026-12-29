import ProbabilityPowering.SquareTail

set_option autoImplicit false

/-! # The square refinement for actual oracle calls -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

theorem ofReal_square_coalescence_constant :
    ENNReal.ofReal ((691 : ℝ) / 64) = (691 : ℝ≥0∞) / 64 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64)]
  norm_num

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem square_oracleCost_le_collision_mean (p : PMF α) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime 2 ω) ∂iidStream p) ≤
      ENNReal.ofReal ((691 : ℝ) / 64) *
        ∫⁻ ω, ENat.toENNReal (collisionTime 2 ω) ∂iidStream p := by
  rw [oracleCost_wald p (by decide), ← meanBlockLength_eq_collisionTime p (by decide)]
  rw [ofReal_square_coalescence_constant]
  exact (mul_le_mul' le_rfl (square_meanMapCount_le p)).trans_eq (mul_comm _ _)

theorem square_oracleCost_collision_order_bound (p : PMF α) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime 2 ω) ∂iidStream p) ≤
      ENNReal.ofReal ((691 : ℝ) / (32 * collisionScale p 2)) := by
  apply (square_oracleCost_le_collision_mean p).trans
  calc
    _ ≤ ENNReal.ofReal ((691 : ℝ) / 64) * ENNReal.ofReal (2 / collisionScale p 2) :=
      mul_le_mul' le_rfl (collisionTime_mean_bounds p (by decide : 0 < 2)).2
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 691 / 64)]
      congr 1
      ring

theorem square_meanCollisionTime_ge_two (p : PMF α) : 2 ≤ meanCollisionTime p 2 := by
  have hm : (2 : ℝ≥0∞) ≤ meanBlockLength p 2 (by decide) := by
    calc
      2 = ∫⁻ _B : CollisionBlock α 2, (2 : ℝ≥0∞)
          ∂(collisionBlockLaw p 2 (by decide)).toMeasure := by simp
      _ ≤ _ := lintegral_mono (fun B => by exact_mod_cast B.k_le_length)
  have hr := ENNReal.toReal_mono (meanBlockLength_ne_top p (by decide : 0 < 2)) hm
  rw [meanBlockLength_eq_collisionTime p (by decide)] at hr
  simpa only [ENNReal.toReal_ofNat, meanCollisionTime] using hr

theorem square_meanOracleCost_le (p : PMF α) :
    meanOracleCost p 2 ≤ ((691 : ℝ) / 64) * meanCollisionTime p 2 := by
  have h := square_oracleCost_le_collision_mean p
  have hfin : ENNReal.ofReal ((691 : ℝ) / 64) *
      (∫⁻ ω, ENat.toENNReal (collisionTime 2 ω) ∂iidStream p) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (collisionTime_mean_ne_top p (by decide))
  have hr := ENNReal.toReal_mono hfin h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 691 / 64),
    meanOracleCost, meanCollisionTime] using hr

theorem square_meanOracleCost_bounds (p : PMF α) :
    meanOracleCost p 2 < 11 * meanCollisionTime p 2 ∧
      11 * meanCollisionTime p 2 ≤ 22 / collisionScale p 2 := by
  constructor
  · apply (square_meanOracleCost_le p).trans_lt
    exact mul_lt_mul_of_pos_right (by norm_num : (691 : ℝ) / 64 < 11)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (square_meanCollisionTime_ge_two p))
  · calc
      11 * meanCollisionTime p 2 ≤ 11 * (2 / collisionScale p 2) :=
        mul_le_mul_of_nonneg_left (meanCollisionTime_bounds p (by decide : 0 < 2)).2 (by norm_num)
      _ = _ := by ring

theorem square_meanOracleCost_lt_scale_bound (p : PMF α) :
    meanOracleCost p 2 < 22 / collisionScale p 2 :=
  (square_meanOracleCost_bounds p).1.trans_le (square_meanOracleCost_bounds p).2

end ProbabilityPowering

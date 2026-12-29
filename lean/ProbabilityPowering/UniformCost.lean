import ProbabilityPowering.TailMean
import ProbabilityPowering.OracleCost

set_option autoImplicit false

/-! # Uniform sample cost of the exact collision-map sampler -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α] {k : ℕ}

theorem oracleCost_le_collision_mean (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≤
      ENNReal.ofReal (coalescenceConstant k) *
        ∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p := by
  rw [oracleCost_wald p (by omega), ← meanBlockLength_eq_collisionTime p (by omega)]
  calc
    meanBlockLength p k (by omega) * meanMapCount p k (by omega) ≤
        meanBlockLength p k (by omega) * ENNReal.ofReal (coalescenceConstant k) :=
      mul_le_mul' le_rfl (meanMapCount_le_coalescenceConstant p hk)
    _ = _ := mul_comm _ _

theorem oracleCost_collision_order_bound (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≤
      ENNReal.ofReal ((k : ℝ) * coalescenceConstant k / collisionScale p k) := by
  apply (oracleCost_le_collision_mean p hk).trans
  calc
    ENNReal.ofReal (coalescenceConstant k) *
        (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≤
        ENNReal.ofReal (coalescenceConstant k) * ENNReal.ofReal ((k : ℝ) / collisionScale p k) :=
      mul_le_mul' le_rfl (collisionTime_mean_bounds p (by omega)).2
    _ = _ := by
      rw [← ENNReal.ofReal_mul (coalescenceConstant_pos (k := k) (by omega)).le]
      congr 1
      ring

theorem oracleCost_mean_ne_top (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (oracleCost_collision_order_bound p hk)

theorem oracleCallTime_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun ω => (ENat.toENNReal (oracleCallTime k ω)).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal (oracleCallTime_isStoppingTime k)).aemeasurable
    (oracleCost_mean_ne_top p hk)

def meanOracleCost (p : PMF α) (k : ℕ) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p).toReal

theorem meanOracleCost_eq_integral (p : PMF α) (hk : 0 < k) :
    meanOracleCost p k = ∫ ω, (ENat.toENNReal (oracleCallTime k ω)).toReal ∂iidStream p := by
  symm
  apply integral_toReal
  · exact (measurable_stoppingTimeENNReal (oracleCallTime_isStoppingTime k)).aemeasurable
  · filter_upwards [iidStream_ae_oracleCallTime_finite p hk] with ω hω
    cases ht : oracleCallTime k ω with
    | top => exact False.elim (hω ht)
    | coe n => change (n : ℝ≥0∞) < ⊤; simp

theorem meanOracleCost_wald (p : PMF α) (hk : 0 < k) :
    meanOracleCost p k = meanCollisionTime p k *
      (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω)) ∂iidStream p).toReal := by
  rw [meanOracleCost, oracleCost_wald_raw p hk, ENNReal.toReal_mul]
  rfl

theorem meanOracleCost_collision_order_bounds (p : PMF α) (hk : 2 ≤ k) :
    meanOracleCost p k ≤ coalescenceConstant k * meanCollisionTime p k ∧
      coalescenceConstant k * meanCollisionTime p k ≤
        (k : ℝ) * coalescenceConstant k / collisionScale p k := by
  constructor
  · have h := oracleCost_le_collision_mean p hk
    have hfin : ENNReal.ofReal (coalescenceConstant k) *
        (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (collisionTime_mean_ne_top p (by omega))
    have hreal := ENNReal.toReal_mono hfin h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (coalescenceConstant_pos (k := k) (by omega)).le,
      meanOracleCost, meanCollisionTime] using hreal
  · calc
      coalescenceConstant k * meanCollisionTime p k ≤ coalescenceConstant k *
          ((k : ℝ) / collisionScale p k) :=
        mul_le_mul_of_nonneg_left (meanCollisionTime_bounds p (by omega)).2
          (coalescenceConstant_pos (k := k) (by omega)).le
      _ = _ := by ring

end ProbabilityPowering

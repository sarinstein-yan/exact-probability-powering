import ProbabilityPowering.ClockVariance
import ProbabilityPowering.UniformPowerMean

set_option autoImplicit false

/-! # Vanishing original-clock error at every fixed power k >= 2 -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def uniformPowerIndex (n k : ℕ) (ω : ℕ → Fin (n + 1)) : ℝ :=
  (ENat.toENNReal (collisionTime k ω)).toReal / uniformPowerScale n k

def uniformPowerClock (n k : ℕ) (z : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) : ℝ :=
  (clockedCollisionTime k z).toReal / uniformPowerScale n k

def uniformPowerErrorProbability (n k : ℕ) (ε : ℝ) : ℝ :=
  (clockedOracleLaw (uniformSource n)).real
    {z | ε ≤ |collisionClockError k z / uniformPowerScale n k|}

theorem measurable_uniformPowerIndex (n k : ℕ) : Measurable (uniformPowerIndex n k) :=
  ((measurable_stoppingTimeENNReal (collisionTime_isStoppingTime k)).ennreal_toReal).div_const _

theorem measurable_uniformPowerClock (n k : ℕ) : Measurable (uniformPowerClock n k) :=
  (measurable_clockedCollisionTime k).ennreal_toReal.div_const _

theorem uniformPowerClock_sub_index (n k : ℕ) (z : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) :
    uniformPowerClock n k z - uniformPowerIndex n k z.1 =
      collisionClockError k z / uniformPowerScale n k := by
  simp only [uniformPowerClock, uniformPowerIndex, collisionClockError, sub_div]

theorem tendsto_uniformPowerScale (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => uniformPowerScale n k) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have he : 0 < 1 - 1 / (k : ℝ) := by
    have hdiv := (div_lt_one (by linarith : 0 < (k : ℝ))).mpr hk'
    linarith
  exact (tendsto_rpow_atTop he).comp hn

theorem uniformPowerErrorProbability_bound (n k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    uniformPowerErrorProbability n k ε ≤ (k : ℝ) / (ε ^ 2 * uniformPowerScale n k) := by
  have hs := uniformPowerScale_pos n k
  have htail := collisionClockError_tail (uniformSource n) hk (mul_pos hε hs)
  have hmean : meanCollisionTime (uniformSource n) k ≤ k * uniformPowerScale n k :=
    (uniform_meanCollisionTime_order_bounds n k hk).2
  have hratio : meanCollisionTime (uniformSource n) k / (ε * uniformPowerScale n k) ^ 2 ≤
      (k : ℝ) / (ε ^ 2 * uniformPowerScale n k) := by
    calc
      _ ≤ (k * uniformPowerScale n k) / (ε * uniformPowerScale n k) ^ 2 :=
        div_le_div_of_nonneg_right hmean (sq_nonneg _)
      _ = _ := by field_simp
  have hprob : clockedOracleLaw (uniformSource n)
      {z | ε ≤ |collisionClockError k z / uniformPowerScale n k|} ≤
        ENNReal.ofReal ((k : ℝ) / (ε ^ 2 * uniformPowerScale n k)) := by
    apply le_trans (measure_mono ?_) (htail.trans (ENNReal.ofReal_le_ofReal hratio))
    intro z hz
    change ε ≤ |collisionClockError k z / uniformPowerScale n k| at hz
    rw [abs_div, abs_of_pos hs] at hz
    exact (le_div_iff₀ hs).mp hz
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hprob

theorem tendsto_uniformPowerErrorProbability (k : ℕ) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformPowerErrorProbability n k ε) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (k : ℝ) / (ε ^ 2 * uniformPowerScale n k))
      atTop (𝓝 0) := by
    convert (tendsto_uniformPowerScale k hk).const_div_atTop ((k : ℝ) / ε ^ 2) using 1
    ext n
    simp only [div_mul_eq_div_div]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => measureReal_nonneg) (fun n => uniformPowerErrorProbability_bound n k (by omega) hε)

theorem uniformPowerClock_survival (n k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (clockedOracleLaw (uniformSource n)).real {z | t < uniformPowerClock n k z} =
      uniformPowerSurvival n k t := by
  have hs := uniformPowerScale_pos n k
  have he : clockedOracleLaw (uniformSource n) {z | t < uniformPowerClock n k z} =
      clockedOracleLaw (uniformSource n)
        {z | ENNReal.ofReal (uniformPowerScale n k * t) < clockedCollisionTime k z} := by
    apply measure_congr
    apply eventuallyEq_set.mpr
    filter_upwards [clockedCollisionTime_ae_finite (uniformSource n) k] with z hz
    change (t < (clockedCollisionTime k z).toReal / uniformPowerScale n k) ↔ _
    rw [lt_div_iff₀ hs, mul_comm t]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hs.le ht) hz).symm
  rw [measureReal_def, he, uniformPower_clock_survival n k hk ht,
    ENNReal.toReal_ofReal (uniformPowerSurvival_nonneg n k hk ht)]

end ProbabilityPowering

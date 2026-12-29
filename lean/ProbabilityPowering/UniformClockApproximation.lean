import ProbabilityPowering.ClockVariance
import ProbabilityPowering.UniformSquareMean

set_option autoImplicit false

/-! # Vanishing clock error at the uniform square collision scale -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def uniformCollisionIndex (n : ℕ) (ω : ℕ → Fin (n + 1)) : ℝ :=
  (ENat.toENNReal (collisionTime 2 ω)).toReal / Real.sqrt ((n : ℝ) + 1)

def uniformCollisionClock (n : ℕ) (z : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) : ℝ :=
  (clockedCollisionTime 2 z).toReal / Real.sqrt ((n : ℝ) + 1)

def uniformClockErrorProbability (n : ℕ) (ε : ℝ) : ℝ :=
  (clockedOracleLaw (uniformSource n)).real
    {z | ε ≤ |collisionClockError 2 z / Real.sqrt ((n : ℝ) + 1)|}

theorem measurable_uniformCollisionIndex (n : ℕ) : Measurable (uniformCollisionIndex n) :=
  ((measurable_stoppingTimeENNReal (collisionTime_isStoppingTime 2)).ennreal_toReal).div_const _

theorem measurable_uniformCollisionClock (n : ℕ) : Measurable (uniformCollisionClock n) :=
  (measurable_clockedCollisionTime 2).ennreal_toReal.div_const _

theorem uniformCollisionClock_sub_index (n : ℕ) (z : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) :
    uniformCollisionClock n z - uniformCollisionIndex n z.1 =
      collisionClockError 2 z / Real.sqrt ((n : ℝ) + 1) := by
  simp only [uniformCollisionClock, uniformCollisionIndex, collisionClockError, sub_div]

theorem uniformSquare_mean_le_sqrt (n : ℕ) :
    meanCollisionTime (uniformSource n) 2 ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
  have h := (meanCollisionTime_bounds (uniformSource n) (k := 2) (by decide)).2
  rw [uniformSource_square_scale] at h
  simpa only [Nat.cast_ofNat, div_div_eq_mul_div, div_one] using h

theorem uniformClockErrorProbability_bound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    uniformClockErrorProbability n ε ≤ 2 / (ε ^ 2 * Real.sqrt ((n : ℝ) + 1)) := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have htail := collisionClockError_tail (uniformSource n) (k := 2) (by decide) (mul_pos hε hs)
  have hratio : meanCollisionTime (uniformSource n) 2 / (ε * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤
      2 / (ε ^ 2 * Real.sqrt ((n : ℝ) + 1)) := by
    calc
      _ ≤ (2 * Real.sqrt ((n : ℝ) + 1)) / (ε * Real.sqrt ((n : ℝ) + 1)) ^ 2 :=
        div_le_div_of_nonneg_right (uniformSquare_mean_le_sqrt n) (sq_nonneg _)
      _ = _ := by field_simp
  have hprob : clockedOracleLaw (uniformSource n)
      {z | ε ≤ |collisionClockError 2 z / Real.sqrt ((n : ℝ) + 1)|} ≤
        ENNReal.ofReal (2 / (ε ^ 2 * Real.sqrt ((n : ℝ) + 1))) := by
    apply le_trans (measure_mono ?_) (htail.trans (ENNReal.ofReal_le_ofReal hratio))
    intro z hz
    change ε ≤ |collisionClockError 2 z / Real.sqrt ((n : ℝ) + 1)| at hz
    rw [abs_div, abs_of_pos hs] at hz
    exact (le_div_iff₀ hs).mp hz
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hprob

theorem tendsto_uniformClockErrorProbability {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => uniformClockErrorProbability n ε) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => 2 / (ε ^ 2 * Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [div_div] using
      (show Tendsto (fun n : ℕ => (2 / ε ^ 2) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) from
        tendsto_uniformSquare_argument (2 / ε ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => measureReal_nonneg) (fun n => uniformClockErrorProbability_bound n hε)

/-- Real normalized-clock survival, identified on the existing product probability space. -/
theorem uniformCollisionClock_survival (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (clockedOracleLaw (uniformSource n)).real {z | t < uniformCollisionClock n z} =
      uniformSquareSurvival n t := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have he : clockedOracleLaw (uniformSource n) {z | t < uniformCollisionClock n z} =
      clockedOracleLaw (uniformSource n)
        {z | ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * t) < clockedCollisionTime 2 z} := by
    apply measure_congr
    apply eventuallyEq_set.mpr
    filter_upwards [clockedCollisionTime_ae_finite (uniformSource n) 2] with z hz
    change (t < (clockedCollisionTime 2 z).toReal / Real.sqrt ((n : ℝ) + 1)) ↔ _
    rw [lt_div_iff₀ hs, mul_comm t]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hs.le ht) hz).symm
  rw [measureReal_def, he, uniformSquare_clock_survival n ht,
    ENNReal.toReal_ofReal (uniformSquareSurvival_nonneg n ht)]

end ProbabilityPowering

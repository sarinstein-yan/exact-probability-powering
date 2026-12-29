import ProbabilityPowering.UniformPowerMomentShift

set_option autoImplicit false

/-! # All positive integer moments of the actual discrete collision count

The lower and upper conditional clock comparisons squeeze every moment
between a convergent clock moment and that moment minus a vanishing finite
correction.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem tendsto_uniformPowerMoment_succ (k r : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMoment n k (r + 1)) atTop
      (𝓝 ((k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) *
        Real.Gamma (1 + ((r : ℝ) + 1) / (k : ℝ)))) := by
  have hc := tendsto_uniformPowerClock_moment k r (by omega)
  have hl := hc.sub (tendsto_uniformPowerMomentCorrection k (r + 1) hk)
  simp only [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hc
  · intro n
    have h := uniformPowerClock_integral_pow_le_index_correction n k r (by omega)
    linarith
  · intro n
    exact uniformPowerIndex_integral_pow_le_clock n k r (by omega)

theorem tendsto_uniformPowerMoment (k r : ℕ) (hk : 2 ≤ k) (hr : 0 < r) :
    Tendsto (fun n => uniformPowerMoment n k r) atTop
      (𝓝 ((k.factorial : ℝ) ^ ((r : ℝ) / (k : ℝ)) *
        Real.Gamma (1 + (r : ℝ) / (k : ℝ)))) := by
  cases r with
  | zero => omega
  | succ r => simpa only [Nat.cast_add, Nat.cast_one] using tendsto_uniformPowerMoment_succ k r hk

theorem uniformPowerIndex_moment_integral_bound (n k r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    uniformPowerMoment n k r ≤ (r : ℝ) *
      ∫ x : ℝ in Ioi 0, x ^ (r - 1) * collisionPhi k x := by
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.add_sub_cancel, integral_pow_mul_collisionPhi]
    simpa only [Nat.cast_add, Nat.cast_one] using uniformPowerIndex_moment_bound n k r hk

end ProbabilityPowering

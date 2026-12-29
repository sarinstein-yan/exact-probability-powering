import ProbabilityPowering.UniformPowerApproximation
import ProbabilityPowering.UniformPowerWeightedSurvival
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

set_option autoImplicit false

/-! # All positive integer moments of the normalized original collision clock

Layer cake identifies the weighted survival integrals with actual clock
moments. Uniform bounds and their Gamma limits follow. The separate discrete
draw-count moment bridge is not assumed here.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem uniformPowerClock_nonneg (n k : ℕ) (z : (ℕ → Fin (n + 1)) × (ℕ → ℝ)) :
    0 ≤ uniformPowerClock n k z :=
  div_nonneg ENNReal.toReal_nonneg (uniformPowerScale_pos n k).le

theorem uniformPowerClock_lintegral_pow (n k r : ℕ) (hk : 0 < k) :
    (∫⁻ z, ENNReal.ofReal (uniformPowerClock n k z ^ (r + 1))
      ∂clockedOracleLaw (uniformSource n)) =
      ENNReal.ofReal (((r : ℝ) + 1) *
        ∫ x : ℝ in Ioi 0, x ^ r * uniformPowerSurvival n k x) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul (clockedOracleLaw (uniformSource n))
    (Eventually.of_forall (uniformPowerClock_nonneg n k))
    (measurable_uniformPowerClock n k).aemeasurable (p := ((r + 1 : ℕ) : ℝ)) (by positivity)
  simp only [Real.rpow_natCast] at h
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  rw [h]
  have he : (∫⁻ x : ℝ in Ioi 0,
      clockedOracleLaw (uniformSource n) {z | x < uniformPowerClock n k z} *
        ENNReal.ofReal (x ^ (r : ℝ))) =
      ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (x ^ r * uniformPowerSurvival n k x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← ofReal_measureReal (measure_ne_top _ _), uniformPowerClock_survival n k hk hx.le,
      Real.rpow_natCast, ← ENNReal.ofReal_mul (uniformPowerSurvival_nonneg n k hk hx.le), mul_comm]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_pow_mul_uniformPowerSurvival n k r hk)]
  · rw [← ENNReal.ofReal_mul (by positivity)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg hx.le r) (uniformPowerSurvival_nonneg n k hk hx.le)

theorem integrable_uniformPowerClock_pow (n k r : ℕ) (hk : 0 < k) :
    Integrable (fun z => uniformPowerClock n k z ^ (r + 1))
      (clockedOracleLaw (uniformSource n)) := by
  have hm : Measurable (fun z => ENNReal.ofReal (uniformPowerClock n k z ^ (r + 1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_uniformPowerClock n k).pow_const _)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (show (∫⁻ z, ENNReal.ofReal (uniformPowerClock n k z ^ (r + 1))
      ∂clockedOracleLaw (uniformSource n)) ≠ ⊤ by
      rw [uniformPowerClock_lintegral_pow n k r hk]
      exact ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (pow_nonneg (uniformPowerClock_nonneg n k _) (r + 1))] using hi

theorem uniformPowerClock_integral_pow (n k r : ℕ) (hk : 0 < k) :
    (∫ z, uniformPowerClock n k z ^ (r + 1) ∂clockedOracleLaw (uniformSource n)) =
      ((r : ℝ) + 1) * ∫ x : ℝ in Ioi 0, x ^ r * uniformPowerSurvival n k x := by
  have h := uniformPowerClock_lintegral_pow n k r hk
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_uniformPowerClock_pow n k r hk)
    (Eventually.of_forall (fun z => pow_nonneg (uniformPowerClock_nonneg n k z) (r + 1)))] at h
  have hn : 0 ≤ ((r : ℝ) + 1) * ∫ x : ℝ in Ioi 0, x ^ r * uniformPowerSurvival n k x := by
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg hx.le r) (uniformPowerSurvival_nonneg n k hk hx.le)
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal
    (integral_nonneg (fun z => pow_nonneg (uniformPowerClock_nonneg n k z) _)),
    ENNReal.toReal_ofReal hn] at hr
  exact hr

theorem uniformPowerClock_moment_bound (n k r : ℕ) (hk : 0 < k) :
    (∫ z, uniformPowerClock n k z ^ (r + 1) ∂clockedOracleLaw (uniformSource n)) ≤
      ((r : ℝ) + 1) * ∑ j ∈ Finset.range k, ((r + j).factorial : ℝ) / (j.factorial : ℝ) := by
  rw [uniformPowerClock_integral_pow n k r hk]
  exact mul_le_mul_of_nonneg_left (integral_pow_mul_uniformPowerSurvival_le n k r hk) (by positivity)

theorem tendsto_uniformPowerClock_moment (k r : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ z, uniformPowerClock n k z ^ (r + 1)
      ∂clockedOracleLaw (uniformSource n)) atTop
      (𝓝 ((k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) *
        Real.Gamma (1 + ((r : ℝ) + 1) / (k : ℝ)))) := by
  have ha : (0 : ℝ) < ((r : ℝ) + 1) / (k : ℝ) := by positivity
  have h := (tendsto_integral_pow_mul_uniformPowerSurvival_gamma k r hk).const_mul ((r : ℝ) + 1)
  have he : ((r : ℝ) + 1) * ((k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) *
      (1 / (k : ℝ)) * Real.Gamma (((r : ℝ) + 1) / (k : ℝ))) =
      (k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) *
        Real.Gamma (1 + ((r : ℝ) + 1) / (k : ℝ)) := by
    rw [add_comm 1, Real.Gamma_add_one ha.ne']
    ring
  simpa only [uniformPowerClock_integral_pow _ k r hk, he] using h

end ProbabilityPowering

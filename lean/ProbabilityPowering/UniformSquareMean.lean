import ProbabilityPowering.UniformSquareClock

set_option autoImplicit false

/-! # The exact uniform square collision mean and its Rayleigh coefficient -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

theorem uniformSquare_poisson_survival (n : ℕ) (t : ℝ≥0) :
    poissonCountsLaw (sourceRates (uniformSource n)) t (poissonNoCollision 2) =
      ENNReal.ofReal (uniformSquareSurvival n ((t : ℝ) / Real.sqrt ((n : ℝ) + 1))) := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have he : Real.sqrt ((n : ℝ) + 1) * ((t : ℝ) / Real.sqrt ((n : ℝ) + 1)) = t := by
    field_simp
  have h := uniformSquare_clock_survival n (div_nonneg t.coe_nonneg hs.le)
  rw [he] at h
  exact (clockedCollision_survival_poissonCounts (uniformSource n) 2 t).symm.trans h

/-- This is the original inclusive oracle collision mean. -/
theorem uniformSquare_mean_integral (n : ℕ) :
    meanCollisionTime (uniformSource n) 2 =
      ∫ t : ℝ in Ioi 0, uniformSquareSurvival n (t / Real.sqrt ((n : ℝ) + 1)) := by
  rw [meanCollisionTime, collisionTime_mean_eq_poisson_integral]
  have he : (∫⁻ t : ℝ in Ioi 0,
      poissonCountsLaw (sourceRates (uniformSource n)) t.toNNReal (poissonNoCollision 2)) =
      ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (uniformSquareSurvival n (t / Real.sqrt ((n : ℝ) + 1))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [uniformSquare_poisson_survival, Real.coe_toNNReal t ht.le]
  rw [he]
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal
      (uniformSquareSurvival n (t / Real.sqrt ((n : ℝ) + 1)))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_uniformSquareSurvival n).comp (continuous_id.div_const _)).measurable
  rw [← integral_toReal hm.aemeasurable (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.toReal_ofReal
    (uniformSquareSurvival_nonneg n (div_nonneg ht.le (Real.sqrt_nonneg _)))

/-- Scaling is an exact change of variables, before taking any limit. -/
theorem uniformSquare_mean_ratio (n : ℕ) :
    meanCollisionTime (uniformSource n) 2 / Real.sqrt ((n : ℝ) + 1) =
      ∫ t : ℝ in Ioi 0, uniformSquareSurvival n t := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h := integral_comp_mul_right_Ioi (uniformSquareSurvival n) 0 (inv_pos.mpr hs)
  simp only [inv_inv, smul_eq_mul, ← div_eq_mul_inv, zero_div] at h
  rw [uniformSquare_mean_integral, h]
  field_simp

theorem integral_rayleigh_survival :
    (∫ t : ℝ in Ioi 0, Real.exp (-(t ^ 2 / 2))) = Real.sqrt (Real.pi / 2) := by
  have he : (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) =
      (fun t => Real.exp (-((1 : ℝ) / 2) * t ^ 2)) := by
    funext t
    congr 1
    ring
  rw [he, integral_gaussian_Ioi]
  have h₁ := Real.sq_sqrt (show 0 ≤ Real.pi / ((1 : ℝ) / 2) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ Real.pi / 2 by positivity)
  have h₃ := Real.sqrt_nonneg (Real.pi / ((1 : ℝ) / 2))
  have h₄ := Real.sqrt_nonneg (Real.pi / 2)
  nlinarith

/-- The leading coefficient concerns actual oracle draws, not just clock time. -/
theorem tendsto_uniformSquare_mean_ratio :
    Tendsto (fun n : ℕ => meanCollisionTime (uniformSource n) 2 /
      Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  simpa only [uniformSquare_mean_ratio, integral_rayleigh_survival] using
    tendsto_integral_uniformSquareSurvival

end ProbabilityPowering

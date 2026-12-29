import ProbabilityPowering.RayleighDensity
import ProbabilityPowering.PoissonIntegrals

set_option autoImplicit false

/-! # The cubic Gaussian integral in the uniform-square intersection constant -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal

theorem integral_gaussian_cubic :
    (∫ x : ℝ in Ioi 0, x ^ 3 * Real.exp (-(x ^ 2 / 2))) = 2 := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => y * Real.exp (-(y / 2)))
    (by norm_num : (2 : ℝ) ≠ 0)
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, Real.rpow_two, smul_eq_mul] at h
  have he : (fun x : ℝ => 2 * x * (x ^ 2 * Real.exp (-(x ^ 2 / 2)))) =
      (fun x => 2 * (x ^ 3 * Real.exp (-(x ^ 2 / 2)))) := by
    funext x
    ring
  rw [he, integral_const_mul] at h
  have hr : (∫ y : ℝ in Ioi 0, y * Real.exp (-(y / 2))) = 4 := by
    have hf : (fun y : ℝ => y * Real.exp (-(y / 2))) =
        (fun y => y ^ 1 * Real.exp (-((1 / 2) * y))) := by
      funext y
      rw [pow_one]
      congr 2
      ring
    rw [hf, integral_pow_mul_exp 1 (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [hr] at h
  linarith

theorem integrableOn_gaussian_cubic :
    IntegrableOn (fun x : ℝ => x ^ 3 * Real.exp (-(x ^ 2 / 2))) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_gaussian_cubic] at hz
  norm_num at hz

theorem lintegral_gaussian_cubic :
    (∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (x ^ 3 * Real.exp (-(x ^ 2 / 2)))) = 2 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_gaussian_cubic,
    integral_gaussian_cubic]
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg hx.le 3) (Real.exp_pos _).le

end ProbabilityPowering

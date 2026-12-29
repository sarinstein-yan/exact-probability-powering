import ProbabilityPowering.ExponentialSimplexDensity

set_option autoImplicit false

/-! # Laplace transform of the actual integer-shape Gamma measure -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem lintegral_exp_monomial (n : ℕ) (b : ℝ) (hb : 0 < b) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ n * Real.exp (-(b * r)))) =
      ENNReal.ofReal ((1 / b) ^ (n + 1) * (n.factorial : ℝ)) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(b * r))) (Ioi 0) := by
    by_contra h
    have hz := integral_undef h
    rw [integral_pow_mul_exp n hb] at hz
    exact (show (0 : ℝ) < (1 / b) ^ (n + 1) * (n.factorial : ℝ) by positivity).ne' hz
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_pow_mul_exp n hb]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (pow_nonneg hr.le n) (Real.exp_pos _).le

theorem lintegral_gamma_nat_laplace (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (-(a * r))) ∂gammaMeasure ((n : ℝ) + 1) 1) =
      ENNReal.ofReal ((1 / (1 + a)) ^ (n + 1)) := by
  rw [lintegral_gamma_nat_density n _ (by fun_prop)]
  have he : (∫⁻ r : ℝ in Ioi 0, exponentialRadialDensity n r *
      ENNReal.ofReal (Real.exp (-(a * r)))) =
      ENNReal.ofReal ((1 / (1 + a)) ^ (n + 1) * (n.factorial : ℝ)) := by
    rw [← lintegral_exp_monomial n (1 + a) (by positivity)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [exponentialRadialDensity, ← ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg hr.le n) (Real.exp_pos _).le)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, ENNReal.ofReal_mul (by positivity)]
  rw [mul_left_comm, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]

end ProbabilityPowering

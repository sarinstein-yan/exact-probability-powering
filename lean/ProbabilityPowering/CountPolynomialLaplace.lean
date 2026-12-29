import ProbabilityPowering.BoundedCountPolynomial
import ProbabilityPowering.PoissonIntegrals

set_option autoImplicit false

/-! # Laplace integrals of bounded-count generating polynomials -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped Classical Polynomial

theorem integrableOn_exp_monomial (j : ℕ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-(r * t))) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_pow_mul_exp j hr] at hz
  exact (show 0 < (1 / r) ^ (j + 1) * (j.factorial : ℝ) by positivity).ne' hz

theorem finiteCountPolynomial_eval (s : Finset ℕ) (t : ℝ) :
    (finiteCountPolynomial s).eval t = ∑ j ∈ s, t ^ j / (j.factorial : ℝ) := by
  simp [finiteCountPolynomial, Polynomial.eval_finset_sum, div_eq_mul_inv, mul_comm]

theorem truncatedExponential_eval (k : ℕ) (t : ℝ) :
    (truncatedExponential k).eval t = expPartial k t := by
  rw [truncatedExponential, finiteCountPolynomial_eval, expPartial]

theorem countPolynomial_laplace_expansion {α : Type*} [Fintype α]
    (s : α → Finset ℕ) (r t : ℝ) :
    Real.exp (-(r * t)) * (∏ a, finiteCountPolynomial (s a)).eval t =
      ∑ g ∈ Fintype.piFinset s,
        (∏ a, ((g a).factorial : ℝ)⁻¹) *
          (t ^ (∑ a, g a) * Real.exp (-(r * t))) := by
  rw [finiteCountPolynomial_prod, Polynomial.eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Polynomial.eval_monomial]
  ring

theorem integrableOn_countPolynomial_laplace {α : Type*} [Fintype α]
    (s : α → Finset ℕ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(r * t)) *
      (∏ a, finiteCountPolynomial (s a)).eval t) (Ioi 0) := by
  simp_rw [countPolynomial_laplace_expansion]
  exact integrable_finset_sum _ (fun g _ =>
    (integrableOn_exp_monomial (∑ a, g a) r hr).const_mul _)

theorem integral_countPolynomial_laplace {α : Type*} [Fintype α]
    (s : α → Finset ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(r * t)) *
      (∏ a, finiteCountPolynomial (s a)).eval t) =
      ∑ g ∈ Fintype.piFinset s,
        ((∑ a, g a).factorial : ℝ) * (r⁻¹) ^ ((∑ a, g a) + 1) *
          ∏ a, ((g a).factorial : ℝ)⁻¹ := by
  simp_rw [countPolynomial_laplace_expansion]
  rw [integral_finset_sum _ (fun g _ =>
    (integrableOn_exp_monomial (∑ a, g a) r hr).const_mul _)]
  apply Finset.sum_congr rfl
  intro g _
  rw [integral_const_mul, integral_pow_mul_exp _ hr, one_div]
  ring

end ProbabilityPowering

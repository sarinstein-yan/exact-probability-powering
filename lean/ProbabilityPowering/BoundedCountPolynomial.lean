import ProbabilityPowering.FiniteCountPolynomial

set_option autoImplicit false

/-! # Coefficients and weighted sums for different per-label count bounds -/

noncomputable section
namespace ProbabilityPowering
open scoped Polynomial Classical
variable {α : Type*} [Fintype α]

theorem finiteCountPolynomial_prod (s : α → Finset ℕ) :
    (∏ a, finiteCountPolynomial (s a)) = ∑ g ∈ Fintype.piFinset s,
      Polynomial.monomial (∑ a, g a) (∏ a, ((g a).factorial : ℝ)⁻¹) := by
  simp only [finiteCountPolynomial]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact polynomial_prod_monomial Finset.univ g (fun a => ((g a).factorial : ℝ)⁻¹)

theorem finiteCountPolynomial_prod_coeff (s : α → Finset ℕ) (j : ℕ) :
    (∏ a, finiteCountPolynomial (s a)).coeff j = ∑ g ∈ Fintype.piFinset s,
      if (∑ a, g a) = j then ∏ a, ((g a).factorial : ℝ)⁻¹ else 0 := by
  rw [finiteCountPolynomial_prod]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

theorem finiteCountPolynomial_weighted_sum (s : α → Finset ℕ) (J : Finset ℕ) (w : ℕ → ℝ)
    (hJ : ∀ g ∈ Fintype.piFinset s, (∑ a, g a) ∈ J) :
    (∑ g ∈ Fintype.piFinset s, w (∑ a, g a) * ∏ a, ((g a).factorial : ℝ)⁻¹) =
      ∑ j ∈ J, w j * (∏ a, finiteCountPolynomial (s a)).coeff j := by
  simp_rw [finiteCountPolynomial_prod_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  symm
  rw [Finset.sum_eq_single (∑ a, g a)]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), mul_zero]
  · exact fun hn => False.elim (hn (hJ g hg))

@[simp] theorem finiteCountPolynomial_singleton (r : ℕ) :
    finiteCountPolynomial {r} = Polynomial.monomial r (r.factorial : ℝ)⁻¹ := by
  simp only [finiteCountPolynomial, Finset.sum_singleton]

@[simp] theorem finiteCountPolynomial_zero : finiteCountPolynomial {0} = 1 := by
  simp [finiteCountPolynomial_singleton]

end ProbabilityPowering

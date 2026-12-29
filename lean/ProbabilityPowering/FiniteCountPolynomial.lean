import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false

/-! # Exact bounded-count generating polynomials

Expanding finite products gives the factorial-weighted count-vector sum,
before any identification with the actual stopping probabilities.
-/

noncomputable section
namespace ProbabilityPowering
open scoped Polynomial Classical

def finiteCountPolynomial (s : Finset ℕ) : ℝ[X] :=
  ∑ r ∈ s, Polynomial.monomial r (r.factorial : ℝ)⁻¹

def truncatedExponential (k : ℕ) : ℝ[X] := finiteCountPolynomial (Finset.range k)

def positiveTruncatedExponential (k : ℕ) : ℝ[X] :=
  finiteCountPolynomial (Finset.Icc 1 (k - 1))

theorem polynomial_prod_monomial {ι : Type*} (s : Finset ι) (d : ι → ℕ) (a : ι → ℝ) :
    (∏ i ∈ s, Polynomial.monomial (d i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
      Polynomial.monomial_mul_monomial]

theorem finiteCountPolynomial_pow (s : Finset ℕ) (n : ℕ) :
    finiteCountPolynomial s ^ n = ∑ g ∈ Fintype.piFinset (fun _ : Fin n => s),
      Polynomial.monomial (∑ i, g i) (∏ i, ((g i).factorial : ℝ)⁻¹) := by
  rw [finiteCountPolynomial, Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro g _
  exact polynomial_prod_monomial Finset.univ g (fun i => ((g i).factorial : ℝ)⁻¹)

theorem finiteCountPolynomial_pow_coeff (s : Finset ℕ) (n j : ℕ) :
    (finiteCountPolynomial s ^ n).coeff j =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin n => s),
        if (∑ i, g i) = j then ∏ i, ((g i).factorial : ℝ)⁻¹ else 0 := by
  rw [finiteCountPolynomial_pow]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

theorem finiteCountPolynomial_pow_coeff_nonneg (s : Finset ℕ) (n j : ℕ) :
    0 ≤ (finiteCountPolynomial s ^ n).coeff j := by
  rw [finiteCountPolynomial_pow_coeff]
  apply Finset.sum_nonneg
  intro g _
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact le_refl 0

theorem finiteCountPolynomial_pow_card {ι : Type*} [Fintype ι] (s : Finset ℕ) :
    finiteCountPolynomial s ^ Fintype.card ι = ∑ g ∈ Fintype.piFinset (fun _ : ι => s),
      Polynomial.monomial (∑ i, g i) (∏ i, ((g i).factorial : ℝ)⁻¹) := by
  have he : finiteCountPolynomial s ^ Fintype.card ι = ∏ _i : ι, finiteCountPolynomial s := by simp
  rw [he, finiteCountPolynomial, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact polynomial_prod_monomial Finset.univ g (fun i => ((g i).factorial : ℝ)⁻¹)

theorem finiteCountPolynomial_pow_card_coeff {ι : Type*} [Fintype ι] (s : Finset ℕ) (j : ℕ) :
    (finiteCountPolynomial s ^ Fintype.card ι).coeff j =
      ∑ g ∈ Fintype.piFinset (fun _ : ι => s),
        if (∑ i, g i) = j then ∏ i, ((g i).factorial : ℝ)⁻¹ else 0 := by
  rw [finiteCountPolynomial_pow_card (ι := ι)]
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

end ProbabilityPowering

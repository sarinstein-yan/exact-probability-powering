import ProbabilityPowering.WinnerCountPolynomial

set_option autoImplicit false

/-! # Shifted coefficient formula for the actual winner/nonwinning-set law -/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical Polynomial
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

theorem uniform_winner_exempt_coefficient (hk : 0 < k) (y : α) (A : Finset α)
    (hy : y ∉ A) :
    ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.winner = y ∧ B.toCollisionMap.exempt = A}).toReal =
      ∑ s ∈ Finset.Icc A.card (A.card * (k - 1)),
        ((k + s - 1).factorial : ℝ) /
          (((k - 1).factorial : ℝ) * (Fintype.card α : ℝ) ^ (k + s)) *
            (positiveTruncatedExponential k ^ A.card).coeff s := by
  rw [uniform_winner_exempt_polynomial hk y A hy]
  symm
  apply Finset.sum_bij (fun s _ => s + (k - 1))
  · intro s hs
    simp only [Finset.mem_Icc] at hs ⊢
    omega
  · intro s hs t ht hst
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨j - (k - 1), ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro s _
    rw [Polynomial.coeff_monomial_mul]
    have hlen : s + (k - 1) = k + s - 1 := by omega
    have hdraw : s + (k - 1) + 1 = k + s := by omega
    rw [hdraw, hlen]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring

end ProbabilityPowering

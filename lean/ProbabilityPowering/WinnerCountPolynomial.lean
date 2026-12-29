import ProbabilityPowering.WinnerCountBounds
import ProbabilityPowering.BoundedCountPolynomial

set_option autoImplicit false

/-! # Generating polynomial for a prescribed winner and nonwinning set

These identities retain the original finite source alphabet. The winner has
exactly k-1 occurrences before the final draw, each other observed label has
between 1 and k-1 occurrences, and every remaining label has zero occurrences.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical Polynomial
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

theorem winnerCountBounds_polynomial (y : α) (A : Finset α) (hy : y ∉ A) :
    (∏ a, finiteCountPolynomial (winnerCountBounds k y A a)) =
      Polynomial.monomial (k - 1) ((k - 1).factorial : ℝ)⁻¹ *
        positiveTruncatedExponential k ^ A.card := by
  have h (a : α) : finiteCountPolynomial (winnerCountBounds k y A a) =
      (if a = y then Polynomial.monomial (k - 1) ((k - 1).factorial : ℝ)⁻¹ else 1) *
        (if a ∈ A then positiveTruncatedExponential k else 1) := by
    by_cases hay : a = y
    · subst a
      simp [winnerCountBounds, hy]
    · by_cases ha : a ∈ A
      · simp [winnerCountBounds, hay, ha, positiveTruncatedExponential]
      · simp [winnerCountBounds, hay, ha]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Finset.prod_ite_mem_eq]
  simp

theorem winnerCountBounds_total (y : α) (A : Finset α) (hy : y ∉ A)
    (g : α → ℕ) (hg : g ∈ Fintype.piFinset (winnerCountBounds k y A)) :
    (∑ a, g a) = (k - 1) + ∑ a ∈ A, g a := by
  have hmem := (Fintype.mem_piFinset.mp hg)
  have hgy : g y = k - 1 := by simpa [winnerCountBounds] using hmem y
  calc
    _ = ∑ a ∈ insert y A, g a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hay : a ≠ y := fun h => ha (by simp [h])
      have haA : a ∉ A := fun h => ha (Finset.mem_insert_of_mem h)
      simpa [winnerCountBounds, hay, haA] using hmem a
    _ = _ := by rw [Finset.sum_insert hy, hgy]

theorem winnerCountBounds_total_mem (y : α) (A : Finset α) (hy : y ∉ A)
    (g : α → ℕ) (hg : g ∈ Fintype.piFinset (winnerCountBounds k y A)) :
    (∑ a, g a) ∈ Finset.Icc ((k - 1) + A.card) ((k - 1) + A.card * (k - 1)) := by
  rw [winnerCountBounds_total y A hy g hg, Finset.mem_Icc]
  have hmem := Fintype.mem_piFinset.mp hg
  have hb (a : α) (ha : a ∈ A) : 1 ≤ g a ∧ g a ≤ k - 1 := by
    have hay : a ≠ y := fun he => hy (he ▸ ha)
    simpa [winnerCountBounds, hay, ha] using hmem a
  have hlo : A.card ≤ ∑ a ∈ A, g a := by
    simpa using (Finset.sum_le_sum (s := A) (f := fun _ => (1 : ℕ))
      (g := g) (fun a ha => (hb a ha).1))
  have hhi : (∑ a ∈ A, g a) ≤ A.card * (k - 1) := by
    simpa using (Finset.sum_le_sum (s := A) (f := g) (g := fun _ => k - 1)
      (fun a ha => (hb a ha).2))
  omega

variable [Nonempty α]

theorem uniform_winner_exempt_polynomial (hk : 0 < k) (y : α) (A : Finset α)
    (hy : y ∉ A) :
    ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.winner = y ∧ B.toCollisionMap.exempt = A}).toReal =
      ∑ j ∈ Finset.Icc ((k - 1) + A.card) ((k - 1) + A.card * (k - 1)),
        (j.factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ (j + 1) *
          (Polynomial.monomial (k - 1) ((k - 1).factorial : ℝ)⁻¹ *
            positiveTruncatedExponential k ^ A.card).coeff j := by
  rw [uniform_winner_exempt_probability hk y A hy]
  have he := finiteCountPolynomial_weighted_sum (winnerCountBounds k y A)
    (Finset.Icc ((k - 1) + A.card) ((k - 1) + A.card * (k - 1)))
    (fun j => (j.factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ (j + 1))
    (by
      intro g hg
      apply winnerCountBounds_total_mem y A hy g
      simpa only [Fintype.mem_piFinset] using hg)
  rw [winnerCountBounds_polynomial y A hy] at he
  convert he using 1
  apply Finset.sum_congr
  · ext g
    simp only [Fintype.mem_piFinset]
  · intro g _
    rfl

end ProbabilityPowering

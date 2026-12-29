import ProbabilityPowering.CollisionCountLaw
import ProbabilityPowering.CountPolynomialLaplace

set_option autoImplicit false

/-! # Exact one-block winner probability with prescribed unseen labels

This is derived from the actual inclusive stopping/count law, not from an
assumed independence at the random winning time.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical Polynomial
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

def winnerAvoidBounds (k : ℕ) (y : α) (A : Finset α) (a : α) : Finset ℕ :=
  if a = y then {k - 1} else if a ∈ A then {0} else Finset.range k

theorem winnerAvoidBounds_mem_iff (hk : 0 < k) (y : α) (A : Finset α)
    (hy : y ∉ A) (g : α → ℕ) :
    g ∈ Fintype.piFinset (winnerAvoidBounds k y A) ↔
      collisionCountCondition k y g ∧ ∀ a ∈ A, g a = 0 := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro hg
    have hgy : g y = k - 1 := by simpa [winnerAvoidBounds] using hg y
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · intro a
      have hga := hg a
      by_cases ha : a = y
      · subst a
        omega
      · by_cases hA : a ∈ A
        · simp only [winnerAvoidBounds, if_neg ha, if_pos hA, Finset.mem_singleton] at hga
          omega
        · simpa [winnerAvoidBounds, ha, hA] using hga
    · intro a ha
      have hay : a ≠ y := fun he => hy (he ▸ ha)
      simpa [winnerAvoidBounds, hay, ha] using hg a
  · rintro ⟨hg, hA⟩ a
    by_cases ha : a = y
    · subst a
      simp only [winnerAvoidBounds, ↓reduceIte, Finset.mem_singleton]
      have h := hg.1
      omega
    · by_cases haA : a ∈ A
      · simp [winnerAvoidBounds, ha, haA, hA a haA]
      · simpa [winnerAvoidBounds, ha, haA] using hg.2 a

theorem collisionBlockLaw_winner_avoid_probability (p : PMF α) (hk : 0 < k)
    (y : α) (A : Finset α) (hy : y ∉ A) :
    (collisionBlockLaw p k hk).toOuterMeasure
      {B | B.winner = y ∧ ∀ a ∈ A, wordCounts B.history a = 0} =
      ∑ g ∈ Fintype.piFinset (winnerAvoidBounds k y A),
        iidCountLaw p (∑ a, g a) g * p y := by
  let s := Fintype.piFinset (winnerAvoidBounds k y A)
  let f := fun B : CollisionBlock α k => (B.winner, wordCounts B.history)
  have he : {B : CollisionBlock α k | B.winner = y ∧
      ∀ a ∈ A, wordCounts B.history a = 0} =
      f ⁻¹' (({y} : Finset α) ×ˢ s : Finset (α × (α → ℕ))) := by
    ext B
    change (B.winner = y ∧ ∀ a ∈ A, wordCounts B.history a = 0) ↔
      (B.winner, wordCounts B.history) ∈ (({y} : Finset α) ×ˢ s)
    rw [Finset.mem_product, Finset.mem_singleton, winnerAvoidBounds_mem_iff hk y A hy]
    constructor
    · rintro ⟨hB, hA⟩
      refine ⟨hB, ⟨?_, B.below⟩, hA⟩
      rw [← hB]
      exact B.count_winner
    · exact fun h => ⟨h.1, h.2.2⟩
  rw [he, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_finset,
    Finset.sum_product, Finset.sum_singleton]
  apply Finset.sum_congr rfl
  intro g hg
  rw [collisionBlockLaw_count_mass,
    if_pos ((winnerAvoidBounds_mem_iff hk y A hy g).mp hg).1]

variable [Nonempty α]

theorem uniform_winner_avoid_probability (hk : 0 < k) (y : α) (A : Finset α)
    (hy : y ∉ A) :
    ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.winner = y ∧ ∀ a ∈ A, wordCounts B.history a = 0}).toReal =
      ∑ g ∈ Fintype.piFinset (winnerAvoidBounds k y A),
        ((∑ a, g a).factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ ((∑ a, g a) + 1) *
          ∏ a, ((g a).factorial : ℝ)⁻¹ := by
  rw [collisionBlockLaw_winner_avoid_probability _ hk y A hy,
    ENNReal.toReal_sum (fun g _ => ENNReal.mul_ne_top
      ((iidCountLaw (PMF.uniformOfFintype α) (∑ a, g a)).apply_ne_top g)
      ((PMF.uniformOfFintype α).apply_ne_top y))]
  apply Finset.sum_congr rfl
  intro g _
  rw [ENNReal.toReal_mul]
  change mass (iidCountLaw (PMF.uniformOfFintype α) (∑ a, g a)) g * _ = _
  rw [iidCountLaw_mass _ _ g rfl, uniform_countWeight, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, pow_succ]
  ring

theorem uniform_winner_avoid_integral_polynomial (hk : 0 < k)
    (y : α) (A : Finset α) (hy : y ∉ A) :
    ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.winner = y ∧ ∀ a ∈ A, wordCounts B.history a = 0}).toReal =
      ∫ t : ℝ in Ioi 0, Real.exp (-((Fintype.card α : ℝ) * t)) *
        (∏ a, finiteCountPolynomial (winnerAvoidBounds k y A a)).eval t := by
  rw [uniform_winner_avoid_probability hk y A hy,
    integral_countPolynomial_laplace _ _ (by exact_mod_cast Fintype.card_pos)]
  apply Finset.sum_congr
  · ext g
    simp only [Fintype.mem_piFinset]
  · intro g _
    rfl

omit [Nonempty α] in
theorem winnerAvoidBounds_polynomial (y : α) (A : Finset α) (hy : y ∉ A) :
    (∏ a, finiteCountPolynomial (winnerAvoidBounds k y A a)) =
      Polynomial.monomial (k - 1) ((k - 1).factorial : ℝ)⁻¹ *
        truncatedExponential k ^ (Fintype.card α - (A.card + 1)) := by
  let R : Finset α := Finset.univ \ insert y A
  have h (a : α) : finiteCountPolynomial (winnerAvoidBounds k y A a) =
      (if a = y then Polynomial.monomial (k - 1) ((k - 1).factorial : ℝ)⁻¹ else 1) *
        (if a ∈ R then truncatedExponential k else 1) := by
    by_cases hay : a = y
    · subst a
      simp [winnerAvoidBounds, R]
    · by_cases ha : a ∈ A
      · simp [winnerAvoidBounds, hay, ha, R]
      · simp [winnerAvoidBounds, hay, ha, R, truncatedExponential]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Finset.prod_ite_mem_eq]
  simp only [Finset.prod_const]
  congr 2
  dsimp only [R]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_insert_of_notMem hy]

omit [Nonempty α] in
theorem winnerAvoidBounds_integrand (y : α) (A : Finset α) (hy : y ∉ A) (t : ℝ) :
    Real.exp (-((Fintype.card α : ℝ) * t)) *
      (∏ a, finiteCountPolynomial (winnerAvoidBounds k y A a)).eval t =
      Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
        Real.exp (-((A.card : ℝ) * t)) *
          collisionPhi k t ^ (Fintype.card α - (A.card + 1)) := by
  have hc : A.card + 1 ≤ Fintype.card α := by
    simpa only [Finset.card_insert_of_notMem hy, Finset.card_univ] using
      Finset.card_le_card (Finset.subset_univ (insert y A))
  have he : (Fintype.card α : ℝ) = 1 + (A.card : ℝ) +
      ((Fintype.card α - (A.card + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hc]
    push_cast
    ring
  have hexp : Real.exp (-((Fintype.card α : ℝ) * t)) =
      Real.exp (-t) * Real.exp (-((A.card : ℝ) * t)) *
        Real.exp (-t) ^ (Fintype.card α - (A.card + 1)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, he]
    congr 1
    ring
  rw [winnerAvoidBounds_polynomial y A hy, Polynomial.eval_mul,
    Polynomial.eval_monomial, Polynomial.eval_pow, truncatedExponential_eval,
    hexp, collisionPhi, mul_pow]
  ring

theorem uniform_winner_avoid_integral (hk : 0 < k)
    (y : α) (A : Finset α) (hy : y ∉ A) :
    ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.winner = y ∧ ∀ a ∈ A, wordCounts B.history a = 0}).toReal =
      ∫ t : ℝ in Ioi 0,
        Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
          Real.exp (-((A.card : ℝ) * t)) *
            collisionPhi k t ^ (Fintype.card α - (A.card + 1)) := by
  rw [uniform_winner_avoid_integral_polynomial hk y A hy]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (winnerAvoidBounds_integrand y A hy)

theorem integrableOn_winner_avoid (y : α) (A : Finset α) (hy : y ∉ A) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
        Real.exp (-((A.card : ℝ) * t)) *
          collisionPhi k t ^ (Fintype.card α - (A.card + 1))) (Ioi 0) := by
  have h := integrableOn_countPolynomial_laplace (winnerAvoidBounds k y A)
    (Fintype.card α : ℝ) (by exact_mod_cast Fintype.card_pos)
  simpa only [winnerAvoidBounds_integrand y A hy] using h

end ProbabilityPowering

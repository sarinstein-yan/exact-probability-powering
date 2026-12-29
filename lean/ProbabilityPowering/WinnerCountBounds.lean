import ProbabilityPowering.CollisionCountLaw

set_option autoImplicit false

/-! # Count-vector bounds for a prescribed winner and other observed labels -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

def winnerCountBounds (k : ℕ) (y : α) (A : Finset α) (a : α) : Finset ℕ :=
  if a = y then {k - 1} else if a ∈ A then Finset.Icc 1 (k - 1) else {0}

theorem winnerCountBounds_mem_iff (hk : 0 < k) (y : α) (A : Finset α) (hy : y ∉ A)
    (g : α → ℕ) :
    g ∈ Fintype.piFinset (winnerCountBounds k y A) ↔
      collisionCountCondition k y g ∧ collisionOtherLabels y g = A := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro hg
    have hgy : g y = k - 1 := by simpa [winnerCountBounds] using hg y
    have hlt : ∀ a, g a < k := by
      intro a
      have hga := hg a
      by_cases ha : a = y
      · subst a
        omega
      · by_cases hA : a ∈ A
        · simp only [winnerCountBounds, if_neg ha, if_pos hA, Finset.mem_Icc] at hga
          omega
        · simp only [winnerCountBounds, if_neg ha, if_neg hA, Finset.mem_singleton] at hga
          omega
    refine ⟨⟨by omega, hlt⟩, ?_⟩
    ext a
    simp only [collisionOtherLabels, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a = y
    · subst a
      simp [hy]
    · have hga := hg a
      by_cases hA : a ∈ A
      · simp only [winnerCountBounds, if_neg ha, if_pos hA, Finset.mem_Icc] at hga
        exact ⟨fun _ => hA, fun _ => ⟨ha, by omega⟩⟩
      · simp only [winnerCountBounds, if_neg ha, if_neg hA, Finset.mem_singleton] at hga
        constructor
        · rintro ⟨_, hpos⟩
          omega
        · exact fun h => False.elim (hA h)
  · rintro ⟨hg, hA⟩ a
    by_cases ha : a = y
    · subst a
      simp only [winnerCountBounds, ↓reduceIte, Finset.mem_singleton]
      have h := hg.1
      omega
    · have haA : a ∈ A ↔ 0 < g a := by
        rw [← hA]
        simp [collisionOtherLabels, ha]
      by_cases hmem : a ∈ A
      · simp only [winnerCountBounds, if_neg ha, if_pos hmem, Finset.mem_Icc]
        have hpos := haA.mp hmem
        have hlt := hg.2 a
        exact ⟨by omega, by omega⟩
      · simp only [winnerCountBounds, if_neg ha, if_neg hmem, Finset.mem_singleton]
        have hn : ¬ 0 < g a := fun h => hmem (haA.mpr h)
        omega

theorem collisionBlockLaw_winner_exempt_probability (p : PMF α) (hk : 0 < k)
    (y : α) (A : Finset α) (hy : y ∉ A) :
    (collisionBlockLaw p k hk).toOuterMeasure {B | B.winner = y ∧ B.toCollisionMap.exempt = A} =
      ∑ g ∈ Fintype.piFinset (winnerCountBounds k y A),
        iidCountLaw p (∑ a, g a) g * p y := by
  let s := Fintype.piFinset (winnerCountBounds k y A)
  let f := fun B : CollisionBlock α k => (B.winner, wordCounts B.history)
  have he : {B : CollisionBlock α k | B.winner = y ∧ B.toCollisionMap.exempt = A} =
      f ⁻¹' (({y} : Finset α) ×ˢ s : Finset (α × (α → ℕ))) := by
    ext B
    change (B.winner = y ∧ B.toCollisionMap.exempt = A) ↔
      (B.winner, wordCounts B.history) ∈ (({y} : Finset α) ×ˢ s)
    rw [Finset.mem_product, Finset.mem_singleton, winnerCountBounds_mem_iff hk y A hy]
    constructor
    · rintro ⟨hB, hA⟩
      refine ⟨hB, ⟨?_, B.below⟩, ?_⟩
      · rw [← hB]
        exact B.count_winner
      · rw [← hB, ← B.exempt_eq_count_support]
        exact hA
    · rintro ⟨hB, _, hA⟩
      change B.winner = y at hB
      change collisionOtherLabels y (wordCounts B.history) = A at hA
      refine ⟨hB, ?_⟩
      rw [B.exempt_eq_count_support, hB]
      exact hA
  rw [he, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_finset,
    Finset.sum_product, Finset.sum_singleton]
  apply Finset.sum_congr rfl
  intro g hg
  rw [collisionBlockLaw_count_mass, if_pos ((winnerCountBounds_mem_iff hk y A hy g).mp hg).1]

variable [Nonempty α]

theorem uniform_winner_exempt_probability (hk : 0 < k) (y : α) (A : Finset α) (hy : y ∉ A) :
    ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.winner = y ∧ B.toCollisionMap.exempt = A}).toReal =
      ∑ g ∈ Fintype.piFinset (winnerCountBounds k y A),
        ((∑ a, g a).factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ ((∑ a, g a) + 1) *
          ∏ a, ((g a).factorial : ℝ)⁻¹ := by
  rw [collisionBlockLaw_winner_exempt_probability _ hk y A hy,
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

end ProbabilityPowering

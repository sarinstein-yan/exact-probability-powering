import ProbabilityPowering.WinnerCoefficient

set_option autoImplicit false

/-! # Exact finite coefficient formula for the number of observed labels

The probability is that of the actual first-collision block. Its decomposition
sums over the winner and the nonwinning set, not an independent surrogate.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical Polynomial
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

theorem collisionBlockLaw_distinct_probability (p : PMF α) (hk : 0 < k) (d : ℕ) :
    (collisionBlockLaw p k hk).toOuterMeasure {B | B.word.toFinset.card = d + 1} =
      ∑ y : α, ∑ A ∈ (Finset.univ.erase y).powersetCard d,
        (collisionBlockLaw p k hk).toOuterMeasure
          {B | B.winner = y ∧ B.toCollisionMap.exempt = A} := by
  let f := fun B : CollisionBlock α k => (B.winner, B.toCollisionMap.exempt)
  let q := (collisionBlockLaw p k hk).map f
  have he : (collisionBlockLaw p k hk).toOuterMeasure
      {B | B.word.toFinset.card = d + 1} =
      q.toOuterMeasure {t | t.1 ∉ t.2 ∧ t.2.card = d} := by
    dsimp only [q]
    rw [PMF.toOuterMeasure_map_apply]
    congr 1
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_preimage, f,
      B.seen_card_eq_exempt_add_one, Nat.add_right_cancel_iff]
    exact ⟨fun h => ⟨B.toCollisionMap.winner_not_mem, h⟩, And.right⟩
  rw [he, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have hsets : (Finset.univ.filter (fun A : Finset α => y ∉ A ∧ A.card = d)) =
      (Finset.univ.erase y).powersetCard d := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_erase, Finset.subset_univ]
  trans ∑ A ∈ Finset.univ.filter (fun A : Finset α => y ∉ A ∧ A.card = d), q (y, A)
  · simp only [Finset.sum_filter, Set.indicator_apply, Set.mem_setOf_eq]
  rw [hsets]
  apply Finset.sum_congr rfl
  intro A _
  rw [← PMF.toOuterMeasure_apply_singleton]
  dsimp only [q]
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext B
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, f,
    Set.mem_setOf_eq]

variable [Nonempty α]

theorem uniform_distinct_coefficient_succ (hk : 0 < k) (d : ℕ) :
    (uniformBlockDistinctLaw α k hk (d + 1)).toReal =
      (Fintype.card α : ℝ) * (Nat.choose (Fintype.card α - 1) d : ℝ) *
        ∑ s ∈ Finset.Icc d (d * (k - 1)),
          ((k + s - 1).factorial : ℝ) /
            (((k - 1).factorial : ℝ) * (Fintype.card α : ℝ) ^ (k + s)) *
              (positiveTruncatedExponential k ^ d).coeff s := by
  have he : uniformBlockDistinctLaw α k hk (d + 1) =
      (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
        {B | B.word.toFinset.card = d + 1} := by
    rw [uniformBlockDistinctLaw, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [he, collisionBlockLaw_distinct_probability]
  have hfin (y : α) (A : Finset α) :
      (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
        {B | B.winner = y ∧ B.toCollisionMap.exempt = A} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  rw [ENNReal.toReal_sum (fun y _ => ENNReal.sum_ne_top.mpr
    (fun A _ => hfin y A))]
  simp_rw [ENNReal.toReal_sum (fun A _ => hfin _ A)]
  trans ∑ _y : α, (Nat.choose (Fintype.card α - 1) d : ℝ) *
    ∑ s ∈ Finset.Icc d (d * (k - 1)),
      ((k + s - 1).factorial : ℝ) /
        (((k - 1).factorial : ℝ) * (Fintype.card α : ℝ) ^ (k + s)) *
          (positiveTruncatedExponential k ^ d).coeff s
  · apply Finset.sum_congr rfl
    intro y _
    trans ∑ _A ∈ (Finset.univ.erase y).powersetCard d,
      ∑ s ∈ Finset.Icc d (d * (k - 1)),
        ((k + s - 1).factorial : ℝ) /
          (((k - 1).factorial : ℝ) * (Fintype.card α : ℝ) ^ (k + s)) *
            (positiveTruncatedExponential k ^ d).coeff s
    · apply Finset.sum_congr rfl
      intro A hA
      have hAc := (Finset.mem_powersetCard.mp hA).2
      have hy : y ∉ A := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp hA).1).2
      rw [uniform_winner_exempt_coefficient hk y A hy, hAc]
    · simp only [Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, nsmul_eq_mul]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The manuscript formula, including d=1 and out-of-range positive d. -/
theorem uniform_distinct_coefficient (hk : 0 < k) (d : ℕ) (hd : 0 < d) :
    (uniformBlockDistinctLaw α k hk d).toReal =
      (Fintype.card α : ℝ) * (Nat.choose (Fintype.card α - 1) (d - 1) : ℝ) *
        ∑ s ∈ Finset.Icc (d - 1) ((d - 1) * (k - 1)),
          ((k + s - 1).factorial : ℝ) /
            (((k - 1).factorial : ℝ) * (Fintype.card α : ℝ) ^ (k + s)) *
              (positiveTruncatedExponential k ^ (d - 1)).coeff s := by
  simpa only [Nat.sub_add_cancel (Nat.one_le_of_lt hd)] using
    uniform_distinct_coefficient_succ (α := α) hk (d - 1)

end ProbabilityPowering

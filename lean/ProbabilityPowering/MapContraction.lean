import ProbabilityPowering.ForwardBlocks

set_option autoImplicit false

/-!
# Expected contraction of a finite image under one fresh collision map

The pair-probability bound is an explicit input to this intermediate lemma.
The manuscript's particular contraction constant remains a separate proof obligation.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α] {k : ℕ}

theorem block_separated_mean (p : PMF α) (hk : 0 < k) (S : Finset α) (a : α) :
    (∫⁻ B : CollisionBlock α k,
      (((S.erase a).filter (fun z => B.toCollisionMap.eval z ≠ B.toCollisionMap.eval a)).card : ℝ≥0∞)
        ∂(collisionBlockLaw p k hk).toMeasure) =
      ∑ z ∈ S.erase a, (collisionBlockLaw p k hk).toMeasure
        {B | B.toCollisionMap.eval z ≠ B.toCollisionMap.eval a} := by
  rw [lintegral_finset_card _ _ (fun z => (Set.to_countable _).measurableSet)]
  rw [tsum_eq_sum (s := S.erase a)]
  · apply Finset.sum_congr rfl
    intro z hz
    congr 1
    ext B
    simp only [Set.mem_setOf_eq, Finset.mem_filter, hz, true_and]
  · intro z hz
    have he : {B : CollisionBlock α k |
        z ∈ (S.erase a).filter (fun y => B.toCollisionMap.eval y ≠ B.toCollisionMap.eval a)} = ∅ := by
      ext B
      simp [hz]
    rw [he, measure_empty]

theorem blockImage_excess_mean_le (p : PMF α) (hk : 0 < k) (ρ : ℝ≥0∞)
    (hpair : ∀ x z : α, x ≠ z → (collisionBlockLaw p k hk).toMeasure
      {B | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} ≤ ρ)
    (S : Finset α) (hS : S.Nonempty) :
    (∫⁻ B : CollisionBlock α k, (((S.image B.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
      ∂(collisionBlockLaw p k hk).toMeasure) ≤ ρ * ((S.card - 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨a, ha⟩ := hS
  calc
    (∫⁻ B : CollisionBlock α k, (((S.image B.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
        ∂(collisionBlockLaw p k hk).toMeasure) ≤
        ∫⁻ B : CollisionBlock α k,
          (((S.erase a).filter (fun z => B.toCollisionMap.eval z ≠ B.toCollisionMap.eval a)).card : ℝ≥0∞)
            ∂(collisionBlockLaw p k hk).toMeasure := by
      apply lintegral_mono
      intro B
      change (((S.image B.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞) ≤
        (((S.erase a).filter (fun z => B.toCollisionMap.eval z ≠ B.toCollisionMap.eval a)).card : ℝ≥0∞)
      exact_mod_cast image_excess_le_separated B.toCollisionMap.eval S a
    _ = ∑ z ∈ S.erase a, (collisionBlockLaw p k hk).toMeasure
        {B | B.toCollisionMap.eval z ≠ B.toCollisionMap.eval a} := block_separated_mean p hk S a
    _ ≤ ∑ _z ∈ S.erase a, ρ := by
      apply Finset.sum_le_sum
      intro z hz
      exact hpair z a (Finset.mem_erase.mp hz).1
    _ = _ := by simp [Finset.card_erase_of_mem ha, nsmul_eq_mul, mul_comm]

end ProbabilityPowering

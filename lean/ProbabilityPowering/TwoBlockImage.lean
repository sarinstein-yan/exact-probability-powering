import ProbabilityPowering.ForwardBlocks

set_option autoImplicit false

/-! # Exact image of a collision map away from full exemption -/

namespace ProbabilityPowering

open scoped Classical

namespace CollisionMap

variable {α : Type*} [DecidableEq α]

theorem image_eq_insert_inter (F : CollisionMap α) (S : Finset α) (h : ¬ S ⊆ F.exempt) :
    S.image F.eval = insert F.winner (S ∩ F.exempt) := by
  obtain ⟨a, ha, hax⟩ := Finset.not_subset.mp h
  ext y
  constructor
  · rintro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxe : x ∈ F.exempt
    · rw [F.eval_of_mem hxe]
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hxe⟩)
    · rw [F.eval_of_not_mem hxe]
      exact Finset.mem_insert_self _ _
  · intro hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_image.mpr ⟨a, ha, F.eval_of_not_mem hax⟩
    · exact Finset.mem_image.mpr ⟨y, (Finset.mem_inter.mp hy).1,
        F.eval_of_mem (Finset.mem_inter.mp hy).2⟩

theorem image_card_one_iff_disjoint (F : CollisionMap α) (S : Finset α)
    (h : ¬ S ⊆ F.exempt) : (S.image F.eval).card = 1 ↔ Disjoint S F.exempt := by
  have hw : F.winner ∉ S ∩ F.exempt :=
    fun hmem => F.winner_not_mem (Finset.mem_inter.mp hmem).2
  rw [image_eq_insert_inter F S h, Finset.card_insert_of_notMem hw]
  simp only [Nat.add_eq_right, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

end CollisionMap

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem forwardBlockImage_two (σ : ℕ → CollisionBlock α k) :
    forwardBlockImage σ 1 = (σ 0).word.toFinset.image (σ 1).toCollisionMap.eval := by
  rw [show 1 = 0 + 1 by rfl, forwardBlockImage_succ]
  rfl

theorem forwardBlockImage_two_singleton_iff (σ : ℕ → CollisionBlock α k)
    (h : ¬ (σ 0).word.toFinset ⊆ (σ 1).toCollisionMap.exempt) :
    (forwardBlockImage σ 1).card = 1 ↔ Disjoint (σ 0).word.toFinset (σ 1).toCollisionMap.exempt := by
  rw [forwardBlockImage_two]
  exact CollisionMap.image_card_one_iff_disjoint _ _ h

end ProbabilityPowering
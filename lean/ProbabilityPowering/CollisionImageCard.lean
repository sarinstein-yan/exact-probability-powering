import ProbabilityPowering.CollisionBlock

set_option autoImplicit false

/-! # Exact cardinality change under one collision map

This is the deterministic transition in the finite-uniform recursion.
It holds on arbitrary ambient label types and does not change the oracle
when the current image shrinks.
-/

namespace ProbabilityPowering
namespace CollisionMap
variable {α : Type*} [DecidableEq α]

theorem image_eq_of_subset_exempt (F : CollisionMap α) (S : Finset α)
    (hS : S ⊆ F.exempt) : S.image F.eval = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [F.eval_of_mem (hS hy)] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, F.eval_of_mem (hS hx)⟩

theorem image_eq_of_not_subset_exempt (F : CollisionMap α) (S : Finset α)
    (hS : ¬ S ⊆ F.exempt) : S.image F.eval = insert F.winner (S ∩ F.exempt) := by
  apply Finset.Subset.antisymm (F.image_subset S)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · obtain ⟨y, hy, he⟩ := Finset.not_subset.mp hS
    exact Finset.mem_image.mpr ⟨y, hy, F.eval_of_not_mem he⟩
  · obtain ⟨hxS, hxE⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_image.mpr ⟨x, hxS, F.eval_of_mem hxE⟩

/-- Every member outside the exemption set collapses to the same winner. -/
theorem image_card_exact (F : CollisionMap α) (S : Finset α) :
    (S.image F.eval).card = S.card - ((S \ F.exempt).card - 1) := by
  by_cases hS : S ⊆ F.exempt
  · rw [F.image_eq_of_subset_exempt S hS,
      Finset.sdiff_eq_empty_iff_subset.mpr hS]
    simp
  · rw [F.image_eq_of_not_subset_exempt S hS,
      Finset.card_insert_of_notMem (by simp [F.winner_not_mem])]
    have hc := Finset.card_inter_add_card_sdiff S F.exempt
    have hp : 0 < (S \ F.exempt).card :=
      Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hS)
    omega

theorem image_card_exact_complement [Fintype α] (F : CollisionMap α) (S : Finset α) :
    (S.image F.eval).card = S.card - ((S ∩ F.exemptᶜ).card - 1) := by
  rw [F.image_card_exact]
  congr 3
  ext x
  simp

theorem image_card_le (F : CollisionMap α) (S : Finset α) :
    (S.image F.eval).card ≤ S.card := by
  rw [F.image_card_exact]
  exact Nat.sub_le _ _

end CollisionMap

namespace CollisionBlock
variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem seen_eq_insert_exempt (B : CollisionBlock α k) :
    B.word.toFinset = insert B.winner B.toCollisionMap.exempt := by
  ext x
  simp only [word, List.mem_toFinset, List.mem_append, List.mem_singleton,
    Finset.mem_insert, mem_exempt]
  tauto

theorem seen_card_eq_exempt_add_one (B : CollisionBlock α k) :
    B.word.toFinset.card = B.toCollisionMap.exempt.card + 1 := by
  rw [B.seen_eq_insert_exempt, Finset.card_insert_of_notMem
    (show B.winner ∉ B.toCollisionMap.exempt from B.toCollisionMap.winner_not_mem)]

theorem exempt_card_eq_seen_sub_one (B : CollisionBlock α k) :
    B.toCollisionMap.exempt.card = B.word.toFinset.card - 1 := by
  rw [B.seen_card_eq_exempt_add_one]
  omega

theorem complement_card_eq [Fintype α] (B : CollisionBlock α k) :
    B.toCollisionMap.exemptᶜ.card = Fintype.card α - B.word.toFinset.card + 1 := by
  rw [Finset.card_compl]
  have hs := B.seen_card_eq_exempt_add_one
  have hu := Finset.card_le_univ B.word.toFinset
  omega

end CollisionBlock
end ProbabilityPowering

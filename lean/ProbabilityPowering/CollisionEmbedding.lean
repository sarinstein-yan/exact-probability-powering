import ProbabilityPowering.RemainingCFTP

set_option autoImplicit false

/-! # Injective changes of labels, including added zero-mass ambient labels -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem pmf_map_embedding_apply {α β : Type*} (p : PMF α) (e : α ↪ β) (a : α) :
    p.map e (e a) = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun h => hb (e.injective h).symm)

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}

def CollisionBlock.embed (B : CollisionBlock α k) (e : α ↪ β) : CollisionBlock β k where
  history := B.history.map e
  winner := e B.winner
  count_winner := by
    simpa only [List.count_map_of_injective _ _ e.injective] using B.count_winner
  below := fun y => by
    by_cases hy : ∃ x, e x = y
    · obtain ⟨x, rfl⟩ := hy
      simpa only [List.count_map_of_injective _ _ e.injective] using B.below x
    · have hnot : y ∉ B.history.map e := by
        intro h
        obtain ⟨x, _, hx⟩ := List.mem_map.mp h
        exact hy ⟨x, hx⟩
      rw [List.count_eq_zero.mpr hnot]
      exact (Nat.zero_le _).trans_lt (B.below B.winner)

@[simp] theorem CollisionBlock.word_embed (B : CollisionBlock α k) (e : α ↪ β) :
    (B.embed e).word = B.word.map e := by simp [CollisionBlock.word, CollisionBlock.embed]

theorem CollisionBlock.embed_injective (e : α ↪ β) :
    Function.Injective (fun B : CollisionBlock α k => B.embed e) := by
  intro B C h
  apply CollisionBlock.ext
  · exact (List.map_injective_iff.mpr e.injective) (congrArg CollisionBlock.history h)
  · exact e.injective (congrArg CollisionBlock.winner h)

@[simp] theorem CollisionBlock.seen_embed (B : CollisionBlock α k) (e : α ↪ β) :
    (B.embed e).word.toFinset = B.word.toFinset.image e := by
  ext x
  simp

@[simp] theorem CollisionBlock.exempt_embed (B : CollisionBlock α k) (e : α ↪ β) :
    (B.embed e).toCollisionMap.exempt = B.toCollisionMap.exempt.image e := by
  change (B.history.map e).toFinset.erase (e B.winner) =
    (B.history.toFinset.erase B.winner).image e
  rw [Finset.image_erase e.injective]
  congr 1
  ext x
  simp

theorem CollisionBlock.eval_embed (B : CollisionBlock α k) (e : α ↪ β) (a : α) :
    (B.embed e).toCollisionMap.eval (e a) = e (B.toCollisionMap.eval a) := by
  have hm : e a ∈ (B.embed e).toCollisionMap.exempt ↔ a ∈ B.toCollisionMap.exempt := by
    rw [CollisionBlock.exempt_embed, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxa⟩
      exact e.injective hxa ▸ hx
    · intro ha
      exact ⟨a, ha, rfl⟩
  simp only [CollisionMap.eval, hm]
  split_ifs <;> rfl

theorem blockMass_embed (p : PMF α) (B : CollisionBlock α k) (e : α ↪ β) :
    blockMass (p.map e) (B.embed e) = blockMass p B := by
  rw [blockMass, CollisionBlock.word_embed, blockMass]
  induction B.word with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, wordWeight_cons, pmf_map_embedding_apply, ih]

variable [Countable α] [Countable β]

theorem collisionBlockLaw_embed (p : PMF α) (hk : 0 < k) (e : α ↪ β) :
    (collisionBlockLaw p k hk).map (fun B => B.embed e) = collisionBlockLaw (p.map e) k hk := by
  apply pmf_eq_of_pointwise_le
  intro C
  by_cases hC : ∃ B : CollisionBlock α k, B.embed e = C
  · obtain ⟨B, rfl⟩ := hC
    let eB : CollisionBlock α k ↪ CollisionBlock β k :=
      ⟨fun B => B.embed e, CollisionBlock.embed_injective e⟩
    change (collisionBlockLaw p k hk).map eB (eB B) ≤ _
    rw [pmf_map_embedding_apply, collisionBlockLaw_apply, collisionBlockLaw_apply, blockMass_embed]
  · rw [PMF.map_apply]
    have hz : (∑' B : CollisionBlock α k,
        if C = B.embed e then (collisionBlockLaw p k hk) B else 0) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro B
      exact if_neg (fun h => hC ⟨B, h.symm⟩)
    rw [hz]
    exact zero_le _

end ProbabilityPowering

import ProbabilityPowering.UniformSquareSurvival
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

set_option autoImplicit false

/-! # Label symmetry and exact set sizes of actual uniform collision blocks -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

namespace CollisionBlock

variable {k : ℕ}

@[simp] theorem relabel_symm (B : CollisionBlock α k) (e : α ≃ β) :
    (B.relabel e).relabel e.symm = B := by
  apply ext
  · simp [relabel, List.map_map, Function.comp_def]
  · simp [relabel]

def relabelEquiv (e : α ≃ β) : CollisionBlock α k ≃ CollisionBlock β k where
  toFun := fun B => B.relabel e
  invFun := fun B => B.relabel e.symm
  left_inv := fun B => B.relabel_symm e
  right_inv := fun B => by simpa using B.relabel_symm e.symm

@[simp] theorem seen_relabel (B : CollisionBlock α k) (e : α ≃ β) :
    (B.relabel e).word.toFinset = B.word.toFinset.image e := by
  ext x
  simp

@[simp] theorem exempt_relabel (B : CollisionBlock α k) (e : α ≃ β) :
    (B.relabel e).toCollisionMap.exempt = B.toCollisionMap.exempt.image e := by
  change (B.history.map e).toFinset.erase (e B.winner) =
    (B.history.toFinset.erase B.winner).image e
  rw [Finset.image_erase e.injective]
  congr 1
  ext x
  simp

theorem square_history_nodup (B : CollisionBlock α 2) : B.history.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  have h := B.below a
  omega

theorem square_winner_mem_history (B : CollisionBlock α 2) : B.winner ∈ B.history := by
  apply List.count_pos_iff.mp
  have h := B.count_winner
  omega

theorem square_seen_eq_history (B : CollisionBlock α 2) :
    B.word.toFinset = B.history.toFinset := by
  ext x
  simp only [word, List.mem_toFinset, List.mem_append, List.mem_singleton]
  exact or_iff_left_of_imp (fun h => h ▸ B.square_winner_mem_history)

theorem square_seen_card (B : CollisionBlock α 2) :
    B.word.toFinset.card = B.word.length - 1 := by
  rw [B.square_seen_eq_history, List.toFinset_card_of_nodup B.square_history_nodup,
    B.word_length]
  omega

theorem square_exempt_card (B : CollisionBlock α 2) :
    B.toCollisionMap.exempt.card = B.word.length - 2 := by
  change (B.history.toFinset.erase B.winner).card = _
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr B.square_winner_mem_history),
    List.toFinset_card_of_nodup B.square_history_nodup, B.word_length]
  omega

end CollisionBlock

omit [DecidableEq α] [DecidableEq β] in
theorem pmf_map_equiv_apply (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hn : b ≠ e a := by
      intro h
      exact ha (e.injective (by simpa using h.symm))
    simp [hn]

omit [DecidableEq α] [DecidableEq β] in
theorem wordWeight_constant {M : Type*} [CommMonoid M] (c : M) (w : List α) :
    wordWeight (fun _ : α => c) w = c ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, pow_succ, mul_comm]

section Uniform

variable [Fintype α] [Nonempty α] {k : ℕ}

theorem uniform_blockMass (B : CollisionBlock α k) :
    blockMass (PMF.uniformOfFintype α) B =
      ((Fintype.card α : ℝ≥0∞)⁻¹) ^ B.word.length := by
  unfold blockMass
  have he : (PMF.uniformOfFintype α : α → ℝ≥0∞) =
      fun _ => (Fintype.card α : ℝ≥0∞)⁻¹ := by
    funext a
    exact PMF.uniformOfFintype_apply a
  rw [he, wordWeight_constant]

theorem uniform_blockMass_relabel (B : CollisionBlock α k) (e : Equiv.Perm α) :
    blockMass (PMF.uniformOfFintype α) (B.relabel e) =
      blockMass (PMF.uniformOfFintype α) B := by
  simp only [uniform_blockMass, CollisionBlock.word_relabel, List.length_map]

theorem uniform_collisionBlockLaw_relabel (hk : 0 < k) (e : Equiv.Perm α) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
      (CollisionBlock.relabelEquiv e) = collisionBlockLaw (PMF.uniformOfFintype α) k hk := by
  apply PMF.ext
  intro B
  rw [pmf_map_equiv_apply]
  change blockMass (PMF.uniformOfFintype α) (B.relabel e.symm) =
    blockMass (PMF.uniformOfFintype α) B
  exact uniform_blockMass_relabel B e.symm

end Uniform

end ProbabilityPowering
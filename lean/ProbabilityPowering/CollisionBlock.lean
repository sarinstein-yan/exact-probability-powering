import ProbabilityPowering.CollisionMap
import Mathlib.Data.List.Count
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option autoImplicit false

/-!
# Legal first-collision words and label exchange

A block is specified by its preterminal history and its final winner. No label
has yet reached k in the history, and the final observation brings the winner's
count to k. This encodes the actual stopping rule rather than a fixed-size group.
-/

namespace ProbabilityPowering

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

structure CollisionBlock (α : Type*) [DecidableEq α] (k : ℕ) where
  history : List α
  winner : α
  count_winner : history.count winner + 1 = k
  below : ∀ x, history.count x < k

namespace CollisionBlock

variable {k : ℕ}

def word (B : CollisionBlock α k) : List α := B.history ++ [B.winner]

@[simp] theorem word_length (B : CollisionBlock α k) :
    B.word.length = B.history.length + 1 := by simp [word]

theorem k_le_length (B : CollisionBlock α k) : k ≤ B.word.length := by
  calc
    k = B.history.count B.winner + 1 := B.count_winner.symm
    _ ≤ B.history.length + 1 := Nat.add_le_add_right List.count_le_length 1
    _ = B.word.length := B.word_length.symm

@[simp] theorem count_word_winner (B : CollisionBlock α k) :
    B.word.count B.winner = k := by
  simpa [word] using B.count_winner

theorem count_word_other (B : CollisionBlock α k) {x : α} (hx : x ≠ B.winner) :
    B.word.count x < k := by
  simpa [word, hx, Ne.symm hx] using B.below x

def toCollisionMap (B : CollisionBlock α k) : CollisionMap α where
  winner := B.winner
  exempt := B.history.toFinset.erase B.winner
  winner_not_mem := Finset.notMem_erase _ _

@[simp] theorem mem_exempt (B : CollisionBlock α k) (x : α) :
    x ∈ B.toCollisionMap.exempt ↔ x ≠ B.winner ∧ x ∈ B.history := by
  simp [toCollisionMap]

theorem image_eq_seen (B : CollisionBlock α k) :
    Set.range B.toCollisionMap.eval = (↑B.word.toFinset : Set α) := by
  rw [CollisionMap.range_eq]
  ext x
  simp [toCollisionMap, word]

theorem transition_iff (B : CollisionBlock α k) {x y : α} (hxy : x ≠ y) :
    B.toCollisionMap.eval x = y ↔ B.winner = y ∧ x ∉ B.history := by
  constructor
  · intro h
    have hx : x ∉ B.toCollisionMap.exempt := by
      intro hx
      exact hxy ((B.toCollisionMap.eval_of_mem hx).symm.trans h)
    have hwin : B.winner = y := (B.toCollisionMap.eval_of_not_mem hx).symm.trans h
    refine ⟨hwin, ?_⟩
    intro hp
    exact hx ((B.mem_exempt x).mpr ⟨by simpa [hwin] using hxy, hp⟩)
  · rintro ⟨hwin, hp⟩
    have hx : x ∉ B.toCollisionMap.exempt := by simp [hp]
    exact (B.toCollisionMap.eval_of_not_mem hx).trans hwin

def relabel (B : CollisionBlock α k) (e : α ≃ β) : CollisionBlock β k where
  history := B.history.map e
  winner := e B.winner
  count_winner := by
    simpa only [List.count_map_of_injective _ _ e.injective] using B.count_winner
  below := fun x => by
    have h := B.below (e.symm x)
    rwa [← List.count_map_of_injective B.history e e.injective (e.symm x), e.apply_symm_apply] at h

@[simp] theorem word_relabel (B : CollisionBlock α k) (e : α ≃ β) :
    (B.relabel e).word = B.word.map e := by simp [word, relabel]

@[ext] theorem ext {B C : CollisionBlock α k} (hp : B.history = C.history)
    (hw : B.winner = C.winner) : B = C := by
  cases B
  cases C
  cases hp
  cases hw
  rfl

theorem swap_twice (B : CollisionBlock α k) (x y : α) :
    (B.relabel (Equiv.swap x y)).relabel (Equiv.swap x y) = B := by
  apply ext
  · simp [relabel, List.map_map, Function.comp_def]
  · simp [relabel]

theorem swap_transition (B : CollisionBlock α k) {x y : α} (hxy : x ≠ y)
    (h : B.toCollisionMap.eval x = y) :
    (B.relabel (Equiv.swap x y)).toCollisionMap.eval y = x := by
  rcases (B.transition_iff hxy).mp h with ⟨hwin, hx⟩
  apply ((B.relabel (Equiv.swap x y)).transition_iff (Ne.symm hxy)).mpr
  constructor
  · simp [relabel, hwin]
  · change y ∉ B.history.map (Equiv.swap x y)
    intro hy
    rcases List.mem_map.mp hy with ⟨z, hz, hzy⟩
    have hzx : z = x := by
      apply (Equiv.swap x y).injective
      simpa using hzy
    exact hx (hzx ▸ hz)

def swapEquiv (x y : α) : CollisionBlock α k ≃ CollisionBlock α k where
  toFun := fun B => B.relabel (Equiv.swap x y)
  invFun := fun B => B.relabel (Equiv.swap x y)
  left_inv := fun B => B.swap_twice x y
  right_inv := fun B => B.swap_twice x y

theorem swap_transition_iff (B : CollisionBlock α k) {x y : α} (hxy : x ≠ y) :
    (B.relabel (Equiv.swap x y)).toCollisionMap.eval y = x ↔
      B.toCollisionMap.eval x = y := by
  constructor
  · intro h
    have h' := (B.relabel (Equiv.swap x y)).swap_transition (Ne.symm hxy) h
    rw [Equiv.swap_comm y x, B.swap_twice] at h'
    exact h'
  · exact B.swap_transition hxy

end CollisionBlock

section WordWeights

variable {M : Type*} [CommMonoid M]

def wordWeight (p : α → M) : List α → M
  | [] => 1
  | x :: xs => p x * wordWeight p xs

omit [DecidableEq α] in
@[simp] theorem wordWeight_nil (p : α → M) : wordWeight p [] = 1 := rfl

omit [DecidableEq α] in
@[simp] theorem wordWeight_cons (p : α → M) (x : α) (xs : List α) :
    wordWeight p (x :: xs) = p x * wordWeight p xs := rfl

omit [DecidableEq α] in
theorem wordWeight_append (p : α → M) (xs ys : List α) :
    wordWeight p (xs ++ ys) = wordWeight p xs * wordWeight p ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

/-- A division-free weight identity, valid even when source masses vanish. -/
theorem wordWeight_swap (p : α → M) (x y : α) (hxy : x ≠ y) (w : List α) :
    p x ^ w.count y * p y ^ w.count x * wordWeight p w =
      p y ^ w.count y * p x ^ w.count x * wordWeight p (w.map (Equiv.swap x y)) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases hax : a = x
    · subst a
      simpa [List.count_cons, hxy, Ne.symm hxy, pow_succ,
        mul_assoc, mul_left_comm, mul_comm] using congrArg (fun t => p x * p y * t) ih
    · by_cases hay : a = y
      · subst a
        simpa [List.count_cons, hxy, Ne.symm hxy, pow_succ,
          mul_assoc, mul_left_comm, mul_comm] using congrArg (fun t => p x * p y * t) ih
      · simpa [List.count_cons, hax, hay, Ne.symm hax, Ne.symm hay,
          Equiv.swap_apply_of_ne_of_ne hax hay, mul_assoc, mul_left_comm, mul_comm]
          using congrArg (fun t => p a * t) ih

/-- The weighted bijection underlying detailed balance for a single collision
transition. -/
theorem collision_transition_weight_balance {k : ℕ} (p : α → M)
    (B : CollisionBlock α k) {x y : α} (hxy : x ≠ y)
    (h : B.toCollisionMap.eval x = y) :
    p x ^ k * wordWeight p B.word =
      p y ^ k * wordWeight p ((B.relabel (Equiv.swap x y)).word) := by
  rcases (B.transition_iff hxy).mp h with ⟨hwin, hx⟩
  have hcountY : B.word.count y = k := by simpa [hwin] using B.count_word_winner
  have hnotX : x ∉ B.word := by simp [CollisionBlock.word, hx, hwin, hxy]
  have hcountX : B.word.count x = 0 := List.count_eq_zero.mpr hnotX
  simpa [hcountY, hcountX] using wordWeight_swap p x y hxy B.word

end WordWeights
end ProbabilityPowering

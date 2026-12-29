import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Basic

set_option autoImplicit false

/-!
# Collision maps and their finite representations

Deterministic part of ProbabilityPowering, `theory.tex` and `proofs.tex`
(finite-representation lemma). No finiteness of the ambient label type is
assumed. A map fixes precisely its exemptions and sends all other labels to its
winner. The representation stores only a finite set of keys and values on those
keys; its default has an explicit witness outside the keys.
-/

namespace ProbabilityPowering

structure CollisionMap (α : Type*) where
  winner : α
  exempt : Finset α
  winner_not_mem : winner ∉ exempt

namespace CollisionMap

variable {α : Type*} [DecidableEq α]

def eval (F : CollisionMap α) (x : α) : α :=
  if x ∈ F.exempt then x else F.winner

@[simp] theorem eval_of_mem (F : CollisionMap α) {x : α}
    (hx : x ∈ F.exempt) : F.eval x = x := by
  simp [eval, hx]

@[simp] theorem eval_of_not_mem (F : CollisionMap α) {x : α}
    (hx : x ∉ F.exempt) : F.eval x = F.winner := by
  simp [eval, hx]

@[simp] theorem eval_winner (F : CollisionMap α) :
    F.eval F.winner = F.winner :=
  F.eval_of_not_mem F.winner_not_mem

omit [DecidableEq α] in
theorem ne_winner_of_mem (F : CollisionMap α) {x : α}
    (hx : x ∈ F.exempt) : x ≠ F.winner := by
  intro h
  exact F.winner_not_mem (h ▸ hx)

@[simp] theorem eval_idempotent (F : CollisionMap α) (x : α) :
    F.eval (F.eval x) = F.eval x := by
  by_cases hx : x ∈ F.exempt
  · simp [hx]
  · simp [hx]

theorem range_eq (F : CollisionMap α) :
    Set.range F.eval = (↑(insert F.winner F.exempt) : Set α) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z ∈ F.exempt
    · simp [hz]
    · simp [hz]
  · intro hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact ⟨F.winner, F.eval_winner⟩
    · exact ⟨x, F.eval_of_mem h⟩

theorem finite_range (F : CollisionMap α) : (Set.range F.eval).Finite := by
  rw [F.range_eq]
  exact Finset.finite_toSet _

theorem eval_ne_eval_iff (F : CollisionMap α) {x z : α} (hxz : x ≠ z) :
    F.eval x ≠ F.eval z ↔ x ∈ F.exempt ∨ z ∈ F.exempt := by
  by_cases hx : x ∈ F.exempt <;> by_cases hz : z ∈ F.exempt
  · simp [hx, hz, hxz]
  · simp [hx, hz, F.ne_winner_of_mem hx]
  · simp [hx, hz, Ne.symm (F.ne_winner_of_mem hz)]
  · simp [hx, hz]

theorem image_subset (F : CollisionMap α) (B : Finset α) :
    B.image F.eval ⊆ insert F.winner (B ∩ F.exempt) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
  by_cases he : z ∈ F.exempt
  · simpa [he] using Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, he⟩)
  · simp [he]

/-- The first map is the most recent; new past maps are appended on the right. -/
def backward : List (CollisionMap α) → α → α
  | [] => id
  | F :: Fs => F.eval ∘ backward Fs

@[simp] theorem backward_nil (x : α) : backward ([] : List (CollisionMap α)) x = x := rfl

@[simp] theorem backward_cons (F : CollisionMap α) (Fs : List (CollisionMap α))
    (x : α) : backward (F :: Fs) x = F.eval (backward Fs x) := rfl

theorem backward_append (Fs Gs : List (CollisionMap α)) :
    backward (Fs ++ Gs) = backward Fs ∘ backward Gs := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
    funext x
    simp only [List.cons_append, backward_cons, Function.comp_apply, ih]

end CollisionMap

/-- A finite table of exceptions, with no redundant values and an attained default.
The values function has finite domain, even on an infinite ambient label type. -/
structure ExceptionMap (α : Type*) where
  default : α
  keys : Finset α
  values : (x : α) → x ∈ keys → α
  canonical : ∀ x hx, values x hx ≠ default
  witness : α
  witness_not_mem : witness ∉ keys

namespace ExceptionMap

variable {α : Type*} [DecidableEq α]

def eval (D : ExceptionMap α) (x : α) : α :=
  if hx : x ∈ D.keys then D.values x hx else D.default

@[simp] theorem eval_of_mem (D : ExceptionMap α) {x : α} (hx : x ∈ D.keys) :
    D.eval x = D.values x hx := by
  simp [eval, hx]

@[simp] theorem eval_of_not_mem (D : ExceptionMap α) {x : α} (hx : x ∉ D.keys) :
    D.eval x = D.default := by
  simp [eval, hx]

@[simp] theorem eval_witness (D : ExceptionMap α) : D.eval D.witness = D.default :=
  D.eval_of_not_mem D.witness_not_mem

theorem eval_ne_default_iff (D : ExceptionMap α) (x : α) :
    D.eval x ≠ D.default ↔ x ∈ D.keys := by
  by_cases hx : x ∈ D.keys
  · simp [hx, D.canonical x hx]
  · simp [hx]

theorem keys_empty_iff_constant (D : ExceptionMap α) :
    D.keys = ∅ ↔ ∃ c, ∀ x, D.eval x = c := by
  constructor
  · intro h
    exact ⟨D.default, fun x => D.eval_of_not_mem (by simp [h])⟩
  · rintro ⟨c, hc⟩
    have hdefault : D.default = c := by simpa using hc D.witness
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (D.eval_ne_default_iff x).mpr hx ((hc x).trans hdefault.symm)

theorem keys_empty_iff_constant_on (D : ExceptionMap α) (S : Set α)
    (hkeys : ∀ x ∈ D.keys, x ∈ S) (hwitness : D.witness ∈ S) :
    D.keys = ∅ ↔ ∃ c, ∀ x ∈ S, D.eval x = c := by
  constructor
  · intro h
    rcases D.keys_empty_iff_constant.mp h with ⟨c, hc⟩
    exact ⟨c, fun x _ => hc x⟩
  · rintro ⟨c, hc⟩
    have hdefault : D.default = c := by simpa using hc D.witness hwitness
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (D.eval_ne_default_iff x).mpr hx ((hc x (hkeys x hx)).trans hdefault.symm)

def ofCollision (F : CollisionMap α) : ExceptionMap α where
  default := F.winner
  keys := F.exempt
  values := fun x _ => x
  canonical := fun _ hx => F.ne_winner_of_mem hx
  witness := F.winner
  witness_not_mem := F.winner_not_mem

@[simp] theorem eval_ofCollision (F : CollisionMap α) (x : α) :
    (ofCollision F).eval x = F.eval x := by
  by_cases hx : x ∈ F.exempt <;> simp [ofCollision, eval, CollisionMap.eval, hx]

/-- Scan all fresh exemptions, as required by Algorithm 1, including keys absent
from the old table. Values are evaluated using the old representation. -/
def update (D : ExceptionMap α) (F : CollisionMap α) : ExceptionMap α where
  default := D.eval F.winner
  keys := F.exempt.filter (fun x => D.eval x ≠ D.eval F.winner)
  values := fun x _ => D.eval x
  canonical := fun _ hx => (Finset.mem_filter.mp hx).2
  witness := F.winner
  witness_not_mem := fun h => F.winner_not_mem (Finset.mem_filter.mp h).1

theorem eval_update (D : ExceptionMap α) (F : CollisionMap α) (x : α) :
    (D.update F).eval x = D.eval (F.eval x) := by
  by_cases hx : x ∈ F.exempt
  · rw [F.eval_of_mem hx]
    by_cases he : D.eval x = D.eval F.winner
    · have hkey : x ∉ (D.update F).keys := by simp [update, he]
      rw [(D.update F).eval_of_not_mem hkey]
      exact he.symm
    · have hkey : x ∈ (D.update F).keys := by simp [update, hx, he]
      rw [(D.update F).eval_of_mem hkey]
      rfl
  · rw [F.eval_of_not_mem hx]
    have hkey : x ∉ (D.update F).keys := by simp [update, hx]
    rw [(D.update F).eval_of_not_mem hkey]
    rfl

theorem update_keys_subset (D : ExceptionMap α) (F : CollisionMap α) :
    (D.update F).keys ⊆ F.exempt := Finset.filter_subset _ _

theorem update_preserves_constant (D : ExceptionMap α) (F : CollisionMap α)
    (h : D.keys = ∅) : (D.update F).keys = ∅ ∧ (D.update F).default = D.default := by
  have hc : ∀ x, D.eval x = D.default := fun x => D.eval_of_not_mem (by simp [h])
  constructor
  · apply (D.update F).keys_empty_iff_constant.mpr
    exact ⟨D.default, fun x => (D.eval_update F x).trans (hc _)⟩
  · exact hc F.winner

def extend (D : ExceptionMap α) : List (CollisionMap α) → ExceptionMap α
  | [] => D
  | F :: Fs => extend (D.update F) Fs

theorem eval_extend (D : ExceptionMap α) (Fs : List (CollisionMap α)) (x : α) :
    (D.extend Fs).eval x = D.eval (CollisionMap.backward Fs x) := by
  induction Fs generalizing D with
  | nil => rfl
  | cons F Fs ih =>
    change ((D.update F).extend Fs).eval x = _
    rw [ih, D.eval_update]
    rfl

/-- The finite representation computed by successive updates is exactly the
backward composition used in the manuscript. -/
theorem represents_backward (F : CollisionMap α) (Fs : List (CollisionMap α)) (x : α) :
    ((ofCollision F).extend Fs).eval x = CollisionMap.backward (F :: Fs) x := by
  rw [eval_extend, eval_ofCollision]
  rfl

end ExceptionMap
end ProbabilityPowering

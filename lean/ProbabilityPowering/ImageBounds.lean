import ProbabilityPowering.CollisionMap

set_option autoImplicit false

/-! Deterministic set and cardinality bounds used in ProbabilityPowering's coalescence proof.
These lemmas require only finite images, never a finite ambient support. -/

namespace ProbabilityPowering
namespace CollisionMap

variable {α : Type*} [DecidableEq α]

def forwardImage (B : Finset α) : List (CollisionMap α) → Finset α
  | [] => B
  | F :: Fs => forwardImage (B.image F.eval) Fs

def survivingOriginal (B : Finset α) : List (CollisionMap α) → Finset α
  | [] => B
  | F :: Fs => survivingOriginal (B ∩ F.exempt) Fs

def winnerSet (Fs : List (CollisionMap α)) : Finset α :=
  (Fs.map CollisionMap.winner).toFinset

@[simp] theorem winnerSet_nil : winnerSet ([] : List (CollisionMap α)) = ∅ := rfl

@[simp] theorem winnerSet_cons (F : CollisionMap α) (Fs : List (CollisionMap α)) :
    winnerSet (F :: Fs) = insert F.winner (winnerSet Fs) := by simp [winnerSet]

theorem mem_survivingOriginal (B : Finset α) (Fs : List (CollisionMap α)) (x : α) :
    x ∈ survivingOriginal B Fs ↔ x ∈ B ∧ ∀ F ∈ Fs, x ∈ F.exempt := by
  induction Fs generalizing B with
  | nil => simp [survivingOriginal]
  | cons F Fs ih => simp [survivingOriginal, ih, and_assoc]

theorem forwardImage_subset (B : Finset α) (Fs : List (CollisionMap α)) :
    forwardImage B Fs ⊆ winnerSet Fs ∪ survivingOriginal B Fs := by
  induction Fs generalizing B with
  | nil => simp [forwardImage, survivingOriginal]
  | cons F Fs ih =>
    intro x hx
    rcases Finset.mem_union.mp (ih (B.image F.eval) hx) with hw | hs
    · exact Finset.mem_union_left _ (by simpa using Finset.mem_insert_of_mem hw)
    · rcases (mem_survivingOriginal _ Fs x).mp hs with ⟨hi, hrest⟩
      rcases Finset.mem_insert.mp (F.image_subset B hi) with hwin | hb
      · exact Finset.mem_union_left _ (by simp [hwin])
      · apply Finset.mem_union_right
        apply (mem_survivingOriginal B (F :: Fs) x).mpr
        refine ⟨(Finset.mem_inter.mp hb).1, ?_⟩
        intro G hG
        rcases List.mem_cons.mp hG with hG | hG
        · subst G
          exact (Finset.mem_inter.mp hb).2
        · exact hrest G hG

theorem forwardImage_card_le (B : Finset α) (Fs : List (CollisionMap α)) :
    (forwardImage B Fs).card ≤ Fs.length + (survivingOriginal B Fs).card := by
  calc
    (forwardImage B Fs).card ≤ (winnerSet Fs ∪ survivingOriginal B Fs).card :=
      Finset.card_le_card (forwardImage_subset B Fs)
    _ ≤ (winnerSet Fs).card + (survivingOriginal B Fs).card := Finset.card_union_le _ _
    _ ≤ Fs.length + (survivingOriginal B Fs).card := by
      apply Nat.add_le_add_right
      simpa [winnerSet] using (Fs.map CollisionMap.winner).toFinset_card_le

/-- With S_1 as the initial image and F_2,...,F_k as Fs, this is the
support-independent image bound's deterministic k-2 term. -/
theorem excess_card_le (B : Finset α) (Fs : List (CollisionMap α))
    (hFs : 0 < Fs.length) :
    (forwardImage B Fs).card - 1 ≤ Fs.length - 1 + (survivingOriginal B Fs).card := by
  have h := forwardImage_card_le B Fs
  omega

end CollisionMap

section Anchor

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The image can contain one anchor value, plus images of inputs separated
from that anchor. The anchor's membership in B is not needed for this bound. -/
theorem image_subset_anchor (f : α → β) (B : Finset α) (a : α) :
    B.image f ⊆ insert (f a) (((B.erase a).filter (fun z => f z ≠ f a)).image f) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
  by_cases he : f z = f a
  · simp [he]
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨?_, hz⟩, he⟩
    intro hza
    exact he (congrArg f hza)

theorem image_excess_le_separated (f : α → β) (B : Finset α) (a : α) :
    (B.image f).card - 1 ≤ ((B.erase a).filter (fun z => f z ≠ f a)).card := by
  have h₁ := Finset.card_le_card (image_subset_anchor f B a)
  have h₂ := Finset.card_insert_le (f a) (((B.erase a).filter (fun z => f z ≠ f a)).image f)
  have h₃ : (((B.erase a).filter (fun z => f z ≠ f a)).image f).card ≤
      ((B.erase a).filter (fun z => f z ≠ f a)).card := Finset.card_image_le
  omega

end Anchor
end ProbabilityPowering

import ProbabilityPowering.CollisionStopping

set_option autoImplicit false

/-!
# Support invariants of the actual finite representation

Every label observed in a positive-probability block belongs to the source
support. The fresh winner is therefore an in-support witness for the default
after every update. Empty keys characterize constancy on the source support.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

omit [DecidableEq α] in
theorem wordWeight_ne_zero_iff (p : α → ℝ≥0∞) (w : List α) :
    wordWeight p w ≠ 0 ↔ ∀ x ∈ w, p x ≠ 0 := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

theorem blockMass_ne_zero_iff (p : PMF α) (B : CollisionBlock α k) :
    blockMass p B ≠ 0 ↔ ∀ x ∈ B.word, x ∈ p.support :=
  wordWeight_ne_zero_iff p B.word

namespace CollisionMap

def Supported (F : CollisionMap α) (S : Set α) : Prop :=
  F.winner ∈ S ∧ ∀ x ∈ F.exempt, x ∈ S

theorem Supported.eval_mem {F : CollisionMap α} {S : Set α}
    (h : F.Supported S) {x : α} (hx : x ∈ S) : F.eval x ∈ S := by
  by_cases he : x ∈ F.exempt
  · rwa [F.eval_of_mem he]
  · rw [F.eval_of_not_mem he]
    exact h.1

end CollisionMap

theorem CollisionBlock.supported_of_mass_ne_zero (p : PMF α) (B : CollisionBlock α k)
    (h : blockMass p B ≠ 0) : B.toCollisionMap.Supported p.support := by
  have hs := (blockMass_ne_zero_iff p B).mp h
  constructor
  · exact hs B.winner (by simp [CollisionBlock.word])
  · intro x hx
    exact hs x (List.mem_append_left _ ((B.mem_exempt x).mp hx).2)

namespace ExceptionMap

def Supported (D : ExceptionMap α) (S : Set α) : Prop :=
  (∀ x ∈ D.keys, x ∈ S) ∧ D.witness ∈ S ∧ ∀ x ∈ S, D.eval x ∈ S

theorem Supported.default_mem {D : ExceptionMap α} {S : Set α}
    (h : D.Supported S) : D.default ∈ S := by
  simpa using h.2.2 D.witness h.2.1

theorem ofCollision_supported (F : CollisionMap α) (S : Set α)
    (h : F.Supported S) : (ofCollision F).Supported S := by
  refine ⟨h.2, h.1, ?_⟩
  intro x hx
  rw [eval_ofCollision]
  exact h.eval_mem hx

theorem update_supported (D : ExceptionMap α) (F : CollisionMap α) (S : Set α)
    (hD : D.Supported S) (hF : F.Supported S) : (D.update F).Supported S := by
  refine ⟨?_, hF.1, ?_⟩
  · intro x hx
    exact hF.2 x (D.update_keys_subset F hx)
  · intro x hx
    rw [eval_update]
    exact hD.2.2 _ (hF.eval_mem hx)

theorem extend_supported (D : ExceptionMap α) (Fs : List (CollisionMap α)) (S : Set α)
    (hD : D.Supported S) (hFs : ∀ F ∈ Fs, F.Supported S) : (D.extend Fs).Supported S := by
  induction Fs generalizing D with
  | nil => exact hD
  | cons F Fs ih =>
    exact ih (D.update F) (D.update_supported F S hD (hFs F (by simp)))
      (fun G hG => hFs G (by simp [hG]))

theorem keys_empty_iff_constant_on_of_supported (D : ExceptionMap α) (S : Set α)
    (hD : D.Supported S) : D.keys = ∅ ↔ ∃ c, ∀ x ∈ S, D.eval x = c :=
  D.keys_empty_iff_constant_on S hD.1 hD.2.1

end ExceptionMap

theorem block_representation_supported (p : PMF α) (B : CollisionBlock α k)
    (Bs : List (CollisionBlock α k)) (hB : blockMass p B ≠ 0)
    (hBs : ∀ C ∈ Bs, blockMass p C ≠ 0) :
    ((ExceptionMap.ofCollision B.toCollisionMap).extend
      (Bs.map CollisionBlock.toCollisionMap)).Supported p.support := by
  apply ExceptionMap.extend_supported
  · exact ExceptionMap.ofCollision_supported _ _ (B.supported_of_mass_ne_zero p hB)
  · intro F hF
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hF
    exact C.supported_of_mass_ne_zero p (hBs C hC)

theorem block_representation_keys_empty_iff (p : PMF α) (B : CollisionBlock α k)
    (Bs : List (CollisionBlock α k)) (hB : blockMass p B ≠ 0)
    (hBs : ∀ C ∈ Bs, blockMass p C ≠ 0) :
    ((ExceptionMap.ofCollision B.toCollisionMap).extend
      (Bs.map CollisionBlock.toCollisionMap)).keys = ∅ ↔
      ∃ c, ∀ x ∈ p.support,
        CollisionMap.backward (B.toCollisionMap :: Bs.map CollisionBlock.toCollisionMap) x = c := by
  have h := ExceptionMap.keys_empty_iff_constant_on_of_supported _ _
    (block_representation_supported p B Bs hB hBs)
  simpa only [ExceptionMap.represents_backward] using h

section Probability

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem iidStream_ae_blockMass_ne_zero (p : PMF α) :
    ∀ᵐ ω ∂iidStream p, ∀ B : CollisionBlock α k,
      ω ∈ prefixEvent B.word → blockMass p B ≠ 0 := by
  filter_upwards [iidStream_ae_mem_support p] with ω hω
  intro B hB
  apply (blockMass_ne_zero_iff p B).mpr
  intro x hx
  rw [← (mem_prefixEvent_iff ω B.word).mp hB] at hx
  simp only [samples, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hω i

end Probability
end ProbabilityPowering

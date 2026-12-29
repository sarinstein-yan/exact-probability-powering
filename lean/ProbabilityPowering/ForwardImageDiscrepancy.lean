import ProbabilityPowering.ForwardBlocks
import ProbabilityPowering.CollisionImageCard

set_option autoImplicit false

/-! # Exact image outside the old-winner and missing-new-winner events -/

namespace ProbabilityPowering
namespace CollisionMap
variable {α : Type*} [DecidableEq α]

theorem survivingOriginal_subset_forwardImage (B : Finset α) (Fs : List (CollisionMap α)) :
    survivingOriginal B Fs ⊆ forwardImage B Fs := by
  induction Fs generalizing B with
  | nil => exact Finset.Subset.refl _
  | cons F Fs ih =>
    intro x hx
    have hm := (mem_survivingOriginal _ _ x).mp hx
    apply ih (B.image F.eval)
    apply (mem_survivingOriginal _ _ x).mpr
    refine ⟨Finset.mem_image.mpr ⟨x, hm.1, F.eval_of_mem (hm.2 F (by simp))⟩, ?_⟩
    intro G hG
    exact hm.2 G (List.mem_cons_of_mem F hG)

theorem survivingOriginal_snoc (B : Finset α) (Fs : List (CollisionMap α))
    (F : CollisionMap α) :
    survivingOriginal B (Fs ++ [F]) = survivingOriginal B Fs ∩ F.exempt := by
  ext x
  simp only [mem_survivingOriginal, Finset.mem_inter, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hB, hF⟩
    exact ⟨⟨hB, fun G hG => hF G (Or.inl hG)⟩, hF F (Or.inr rfl)⟩
  · rintro ⟨⟨hB, hFs⟩, hF⟩
    refine ⟨hB, ?_⟩
    intro G hG
    rcases hG with hG | rfl
    · exact hFs G hG
    · exact hF

theorem forwardImage_inter_eq_survivingOriginal (B : Finset α)
    (Fs : List (CollisionMap α)) (F : CollisionMap α)
    (hOld : ∀ G ∈ Fs, G.winner ∉ F.exempt) :
    forwardImage B Fs ∩ F.exempt = survivingOriginal B (Fs ++ [F]) := by
  rw [survivingOriginal_snoc]
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hi, he⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp (forwardImage_subset B Fs hi) with hw | hs
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      exact False.elim (hOld G hG he)
    · exact Finset.mem_inter.mpr ⟨hs, he⟩
  · intro x hx
    exact Finset.mem_inter.mpr ⟨survivingOriginal_subset_forwardImage B Fs
      (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩

theorem forwardImage_snoc_eq_insert (B : Finset α) (Fs : List (CollisionMap α))
    (F : CollisionMap α) (hOld : ∀ G ∈ Fs, G.winner ∉ F.exempt)
    (hNew : ¬ forwardImage B Fs ⊆ F.exempt) :
    forwardImage B (Fs ++ [F]) = insert F.winner (survivingOriginal B (Fs ++ [F])) := by
  rw [forwardImage_snoc, F.image_eq_of_not_subset_exempt _ hNew,
    forwardImage_inter_eq_survivingOriginal B Fs F hOld]

theorem forwardImage_snoc_excess_eq (B : Finset α) (Fs : List (CollisionMap α))
    (F : CollisionMap α) (hOld : ∀ G ∈ Fs, G.winner ∉ F.exempt)
    (hNew : ¬ forwardImage B Fs ⊆ F.exempt) :
    (forwardImage B (Fs ++ [F])).card - 1 = (survivingOriginal B (Fs ++ [F])).card := by
  rw [forwardImage_snoc_eq_insert B Fs F hOld hNew]
  have hn : F.winner ∉ survivingOriginal B (Fs ++ [F]) := by
    rw [survivingOriginal_snoc]
    simp only [Finset.mem_inter, not_and]
    exact fun _ => F.winner_not_mem
  rw [Finset.card_insert_of_notMem hn]
  omega

end CollisionMap

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem blockSurvivors_succ (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockSurvivors σ (n + 1) = blockSurvivors σ n ∩ (σ (n + 1)).toCollisionMap.exempt := by
  simp only [blockSurvivors, samples_succ, List.map_append, List.map_singleton,
    CollisionMap.survivingOriginal_snoc, shiftStream, Nat.add_comm 1 n]

theorem forwardBlockImage_excess_eq_of_no_exceptions (σ : ℕ → CollisionBlock α k)
    (n : ℕ) (hOld : ∀ j < n, (σ (j + 1)).winner ∉ (σ (n + 1)).toCollisionMap.exempt)
    (hNew : ¬ forwardBlockImage σ n ⊆ (σ (n + 1)).toCollisionMap.exempt) :
    (forwardBlockImage σ (n + 1)).card - 1 = (blockSurvivors σ (n + 1)).card := by
  have hOld' : ∀ G ∈ (samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap,
      G.winner ∉ (σ (n + 1)).toCollisionMap.exempt := by
    intro G hG
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hG
    obtain ⟨j, hj, hBj⟩ := List.mem_iff_getElem.mp hB
    rw [samples_length] at hj
    rw [samples_getElem _ n j hj] at hBj
    subst B
    simpa only [shiftStream, Nat.add_comm 1 j] using hOld j hj
  have h := CollisionMap.forwardImage_snoc_excess_eq (σ 0).word.toFinset
    ((samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap)
    (σ (n + 1)).toCollisionMap hOld' hNew
  simpa only [forwardBlockImage, blockSurvivors, samples_succ, List.map_append,
    List.map_singleton, shiftStream, Nat.add_comm 1 n] using h

theorem forwardBlockImage_discrepancy_implies_exception (σ : ℕ → CollisionBlock α k)
    (n : ℕ) (h : (forwardBlockImage σ (n + 1)).card - 1 ≠
      (blockSurvivors σ (n + 1)).card) :
    (∃ j < n, (σ (j + 1)).winner ∈ (σ (n + 1)).toCollisionMap.exempt) ∨
      forwardBlockImage σ n ⊆ (σ (n + 1)).toCollisionMap.exempt := by
  by_contra he
  push_neg at he
  exact h (forwardBlockImage_excess_eq_of_no_exceptions σ n he.1 he.2)

end ProbabilityPowering

import ProbabilityPowering.ForwardImageDiscrepancy
import ProbabilityPowering.OracleIntersectionMixtureData
import ProbabilityPowering.ImageIteration

set_option autoImplicit false

/-! # The intersection in the actual forward image equals the Poisson-limit intersection -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem mem_blockSurvivors (σ : ℕ → CollisionBlock α k) (m : ℕ) (a : α) :
    a ∈ blockSurvivors σ m ↔ a ∈ (σ 0).word.toFinset ∧
      ∀ j < m, a ∈ (σ (j + 1)).toCollisionMap.exempt := by
  induction m with
  | zero => simp [blockSurvivors, samples, CollisionMap.survivingOriginal]
  | succ m ih =>
    rw [blockSurvivors_succ, Finset.mem_inter, ih]
    constructor
    · rintro ⟨⟨h0, hprev⟩, hlast⟩
      refine ⟨h0, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hprev j hj
      · exact hlast
    · rintro ⟨h0, hrest⟩
      exact ⟨⟨h0, fun j hj => hrest j (by omega)⟩, hrest m (by omega)⟩

theorem blockSurvivors_eq_subsetVectorIntersection [Fintype α]
    (σ : ℕ → CollisionBlock α k) (m : ℕ) :
    blockSurvivors σ m =
      subsetVectorIntersection (fun i : Fin (m + 1) => collisionSetFeature k i (σ i)) := by
  ext a
  simp only [mem_blockSurvivors, subsetVectorIntersection, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, hrest⟩ i
    by_cases hi : i.val = 0
    · simpa only [collisionSetFeature, hi, if_pos rfl] using h0
    · have hj : i.val - 1 < m := by omega
      have he : i.val - 1 + 1 = i.val := by omega
      simpa only [collisionSetFeature, if_neg hi, he] using hrest (i.val - 1) hj
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [collisionSetFeature, Fin.val_zero, if_pos rfl] using h 0
    · intro j hj
      have he : j + 1 ≠ 0 := by omega
      simpa only [collisionSetFeature, if_neg he] using h ⟨j + 1, by omega⟩

local instance imageBridgeFinsetMeasurable : MeasurableSpace (Finset α) := ⊤

theorem measurable_blockSurvivors [Fintype α] (m : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => blockSurvivors σ m) := by
  have he : (fun σ : ℕ → CollisionBlock α k => blockSurvivors σ m) =
      subsetVectorIntersection ∘ (fun σ (i : Fin (m + 1)) => collisionSetFeature k i (σ i)) := by
    funext σ
    exact blockSurvivors_eq_subsetVectorIntersection σ m
  rw [he]
  apply (measurable_of_countable subsetVectorIntersection).comp
  exact measurable_pi_lambda _ (fun i =>
    (measurable_of_countable (collisionSetFeature k i)).comp (measurable_pi_apply (i : ℕ)))

theorem uniformOracleIntersectionCard_eq_blockSurvivors (n k : ℕ) (hk : 0 < k)
    (ω : ℕ → Fin (n + 1)) :
    uniformOracleIntersectionCard n k hk ω = (blockSurvivors (decodedBlocks k hk ω) (k - 1)).card := by
  cases k with
  | zero => omega
  | succ l =>
    exact congrArg Finset.card (blockSurvivors_eq_subsetVectorIntersection
      (decodedBlocks (l + 1) hk ω) l).symm

theorem measurableSet_forwardImage_discrepancy [Fintype α] (m : ℕ) :
    MeasurableSet {σ : ℕ → CollisionBlock α k |
      (forwardBlockImage σ m).card - 1 ≠ (blockSurvivors σ m).card} := by
  exact ((Set.to_countable {z : Finset α × Finset α | z.1.card - 1 ≠ z.2.card}).measurableSet).preimage
    ((measurable_forwardBlockImage m).prodMk (measurable_blockSurvivors m))

end ProbabilityPowering

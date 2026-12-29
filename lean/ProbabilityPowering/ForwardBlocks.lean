import ProbabilityPowering.BlockIntersection
import ProbabilityPowering.ImageBounds

set_option autoImplicit false

/-!
# The support-independent forward-image expectation after k blocks

The finite image is the range of the forward composition of the original
collision maps. Its n index denotes n+1 blocks, including the first map.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace CollisionMap

variable {α : Type*} [DecidableEq α]

def forward (Fs : List (CollisionMap α)) : α → α := backward Fs.reverse

@[simp] theorem forward_nil : forward ([] : List (CollisionMap α)) = id := rfl

theorem forward_cons (F : CollisionMap α) (Fs : List (CollisionMap α)) :
    forward (F :: Fs) = forward Fs ∘ F.eval := by
  funext x
  simp [forward, List.reverse_cons, backward_append]

@[simp] theorem forward_singleton (F : CollisionMap α) : forward [F] = F.eval := by
  rw [forward_cons, forward_nil]
  rfl

theorem forward_append (Fs Gs : List (CollisionMap α)) :
    forward (Fs ++ Gs) = forward Gs ∘ forward Fs := by
  rw [forward, List.reverse_append, backward_append]
  rfl

theorem forwardImage_eq_image (B : Finset α) (Fs : List (CollisionMap α)) :
    forwardImage B Fs = B.image (forward Fs) := by
  induction Fs generalizing B with
  | nil => simp [forwardImage]
  | cons F Fs ih => rw [forwardImage, ih, Finset.image_image, forward_cons]

theorem forwardImage_snoc (B : Finset α) (Fs : List (CollisionMap α)) (F : CollisionMap α) :
    forwardImage B (Fs ++ [F]) = (forwardImage B Fs).image F.eval := by
  simp only [forwardImage_eq_image, forward_append, forward_singleton, Finset.image_image]

theorem forwardImage_nonempty (B : Finset α) (hB : B.Nonempty) (Fs : List (CollisionMap α)) :
    (forwardImage B Fs).Nonempty := by
  rw [forwardImage_eq_image]
  exact hB.image _

theorem range_forward_blocks {k : ℕ} (B : CollisionBlock α k) (Bs : List (CollisionBlock α k)) :
    Set.range (forward ((B :: Bs).map CollisionBlock.toCollisionMap)) =
      (forwardImage B.word.toFinset (Bs.map CollisionBlock.toCollisionMap) : Set α) := by
  rw [List.map_cons, forward_cons, Set.range_comp, B.image_eq_seen, forwardImage_eq_image,
    Finset.coe_image]

end CollisionMap

theorem samples_succ_head {β : Type*} (ω : ℕ → β) (n : ℕ) :
    samples ω (n + 1) = ω 0 :: samples (shiftStream ω 1) n := by
  have h1 : samples ω 1 = [ω 0] := by simp [samples]
  calc
    samples ω (n + 1) = samples ω (1 + n) := by rw [Nat.add_comm n 1]
    _ = samples ω 1 ++ samples (shiftStream ω 1) n := samples_add ω 1 n
    _ = _ := by rw [h1]; rfl

theorem mem_samples_of_lt {β : Type*} (ω : ℕ → β) {n i : ℕ} (hi : i < n) :
    ω i ∈ samples ω n := by
  rw [← samples_getElem ω n i hi]
  exact List.getElem_mem _

variable {α : Type*} [DecidableEq α] {k : ℕ}

def forwardBlockImage (σ : ℕ → CollisionBlock α k) (n : ℕ) : Finset α :=
  CollisionMap.forwardImage (σ 0).word.toFinset
    ((samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap)

def blockSurvivors (σ : ℕ → CollisionBlock α k) (n : ℕ) : Finset α :=
  CollisionMap.survivingOriginal (σ 0).word.toFinset
    ((samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap)

theorem forwardBlockImage_range (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    Set.range (CollisionMap.forward ((samples σ (n + 1)).map CollisionBlock.toCollisionMap)) =
      (forwardBlockImage σ n : Set α) := by
  rw [samples_succ_head]
  exact CollisionMap.range_forward_blocks (σ 0) (samples (shiftStream σ 1) n)

theorem forwardBlockImage_nonempty (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (forwardBlockImage σ n).Nonempty := by
  apply CollisionMap.forwardImage_nonempty
  refine ⟨(σ 0).winner, ?_⟩
  simp [CollisionBlock.word]

theorem forwardBlockImage_succ (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    forwardBlockImage σ (n + 1) = (forwardBlockImage σ n).image (σ (n + 1)).toCollisionMap.eval := by
  simp only [forwardBlockImage, samples_succ, List.map_append, List.map_singleton,
    CollisionMap.forwardImage_snoc, shiftStream, Nat.add_comm 1 n]

theorem blockSurvivors_subset_seen (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockSurvivors σ n ⊆ blockSeenIntersection σ n := by
  intro a ha
  obtain ⟨hfirst, hrest⟩ := (CollisionMap.mem_survivingOriginal _ _ a).mp ha
  apply (mem_blockSeenIntersection σ n a).mpr
  intro i hi
  cases i with
  | zero => exact List.mem_toFinset.mp hfirst
  | succ j =>
    have hj : j < n := by have h := Finset.mem_range.mp hi; omega
    have hb : (σ (j + 1)).toCollisionMap ∈
        (samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap := by
      apply List.mem_map.mpr
      refine ⟨shiftStream σ 1 j, mem_samples_of_lt _ hj, ?_⟩
      simp [shiftStream, Nat.add_comm]
    have hx := ((σ (j + 1)).mem_exempt a).mp (hrest _ hb)
    exact List.mem_append_left _ hx.2

theorem forwardBlockImage_excess_le (σ : ℕ → CollisionBlock α k) (n : ℕ) (hn : 0 < n) :
    (forwardBlockImage σ n).card - 1 ≤ n - 1 + (blockSeenIntersection σ n).card := by
  have hlen : 0 < ((samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap).length := by
    simpa only [List.length_map, samples_length] using hn
  have h := CollisionMap.excess_card_le (σ 0).word.toFinset
    ((samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap) hlen
  rw [List.length_map, samples_length] at h
  exact h.trans (Nat.add_le_add_left (Finset.card_le_card (blockSurvivors_subset_seen σ n)) _)

variable [Countable α]

theorem measurable_forwardBlockImage_excess (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => (((forwardBlockImage σ n).card - 1 : ℕ) : ℝ≥0∞)) := by
  letI : MeasurableSpace (List (CollisionBlock α k)) := ⊤
  let f : List (CollisionBlock α k) → ℝ≥0∞ := fun Bs => match Bs with
    | [] => 0
    | B :: Bs => ((CollisionMap.forwardImage B.word.toFinset
        (Bs.map CollisionBlock.toCollisionMap)).card - 1 : ℕ)
  have he : (fun σ : ℕ → CollisionBlock α k => (((forwardBlockImage σ n).card - 1 : ℕ) : ℝ≥0∞)) =
      f ∘ (fun σ => samples σ (n + 1)) := by
    funext σ
    rw [Function.comp_apply, samples_succ_head]
    rfl
  rw [he]
  exact (measurable_of_countable f).comp (measurable_samples_top (n + 1))

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem blockSurvivors_collision_mean_le (p : PMF α) (hk : 0 < k) :
    (∫⁻ σ, ((blockSurvivors σ (k - 1)).card : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k hk)) ≤ (k : ℝ≥0∞) ^ k := by
  apply le_trans (lintegral_mono ?_) (blockSeenIntersection_collision_mean_le p hk)
  intro σ
  change ((blockSurvivors σ (k - 1)).card : ℝ≥0∞) ≤
    ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
  exact_mod_cast Finset.card_le_card (blockSurvivors_subset_seen σ (k - 1))

theorem forwardBlockImage_collision_mean_le (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ σ, (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k (by omega))) ≤
        ((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k := by
  have hk0 : 0 < k := by omega
  calc
    (∫⁻ σ, (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
        ∂iidStream (collisionBlockLaw p k hk0)) ≤
        ∫⁻ σ, ((k - 2 : ℕ) : ℝ≥0∞) + ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
          ∂iidStream (collisionBlockLaw p k hk0) := by
      apply lintegral_mono
      intro σ
      have hd := forwardBlockImage_excess_le σ (k - 1) (by omega)
      have hd' : (forwardBlockImage σ (k - 1)).card - 1 ≤
          k - 2 + (blockSeenIntersection σ (k - 1)).card := by omega
      change (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞) ≤
        ((k - 2 : ℕ) : ℝ≥0∞) + ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
      exact_mod_cast hd'
    _ = ((k - 2 : ℕ) : ℝ≥0∞) +
        ∫⁻ σ, ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
          ∂iidStream (collisionBlockLaw p k hk0) := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := by
      simpa only [add_comm] using add_le_add_left (blockSeenIntersection_collision_mean_le p hk0)
        ((k - 2 : ℕ) : ℝ≥0∞)

theorem forwardBlockImage_collision_mean_ne_top (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ σ, (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k (by omega))) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.pow_ne_top (by simp)⟩)
    (forwardBlockImage_collision_mean_le p hk)

theorem forwardBlockImage_collision_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun σ : ℕ → CollisionBlock α k => (((forwardBlockImage σ (k - 1)).card - 1 : ℕ) : ℝ))
      (iidStream (collisionBlockLaw p k (by omega))) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (measurable_forwardBlockImage_excess (α := α) (k := k) (k - 1)).aemeasurable
    (forwardBlockImage_collision_mean_ne_top p hk)
  simpa only [ENNReal.toReal_natCast] using h

theorem oracle_forwardBlockImage_collision_mean_le (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, (((forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream p) ≤ ((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k := by
  have h := forwardBlockImage_collision_mean_le p hk
  rw [← decodedBlocks_law p (by omega), lintegral_map (measurable_forwardBlockImage_excess (k - 1))
    (measurable_decodedBlocks (by omega))] at h
  exact h

end ProbabilityPowering

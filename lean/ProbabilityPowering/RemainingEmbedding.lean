import ProbabilityPowering.CollisionEmbedding

set_option autoImplicit false

/-! # Exact remaining and CFTP means are unchanged by added zero-mass labels -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}

theorem CollisionBlock.image_embed (B : CollisionBlock α k) (e : α ↪ β) (S : Finset α) :
    (S.image e).image (B.embed e).toCollisionMap.eval = (S.image B.toCollisionMap.eval).image e := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext a
  exact B.eval_embed e a

theorem remainingImage_embed (e : α ↪ β) (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    remainingImage (S.image e) (fun i => (σ i).embed e) n = (remainingImage S σ n).image e := by
  induction n with
  | zero => simp only [remainingImage_zero]
  | succ n ih =>
    rw [remainingImage_succ, remainingImage_succ, ih, CollisionBlock.image_embed]

theorem remainingImage_embed_card (e : α ↪ β) (S : Finset α)
    (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (remainingImage (S.image e) (fun i => (σ i).embed e) n).card = (remainingImage S σ n).card := by
  rw [remainingImage_embed, Finset.card_image_of_injective _ e.injective]

variable [Countable α] [Countable β]

omit [Countable β] in
theorem measurable_embedBlockStream (e : α ↪ β) :
    Measurable (fun σ : ℕ → CollisionBlock α k => fun i => (σ i).embed e) :=
  measurable_pi_lambda _ (fun i => (measurable_of_countable (fun B : CollisionBlock α k => B.embed e)).comp
    (measurable_pi_apply i))

theorem iidBlocks_embed_law (p : PMF α) (hk : 0 < k) (e : α ↪ β) :
    (iidStream (collisionBlockLaw p k hk)).map (fun σ i => (σ i).embed e) =
      iidStream (collisionBlockLaw (p.map e) k hk) := by
  rw [iidStream, Measure.infinitePi_map_pi
    (fun _ : ℕ => (collisionBlockLaw p k hk).toMeasure)
    (fun _ => measurable_of_countable (fun B : CollisionBlock α k => B.embed e))]
  simp only [PMF.toMeasure_map _ _ (measurable_of_countable _), collisionBlockLaw_embed]
  rfl

theorem remainingMapTail_embed (p : PMF α) (hk : 0 < k) (e : α ↪ β) (S : Finset α) (n : ℕ) :
    remainingMapTail (p.map e) hk (S.image e) n = remainingMapTail p hk S n := by
  rw [remainingMapTail, ← iidBlocks_embed_law p hk e,
    Measure.map_apply (measurable_embedBlockStream e) (measurableSet_remainingMapTime_tail _ n)]
  unfold remainingMapTail
  congr 1
  ext σ
  change ((n : WithTop ℕ) < remainingMapTime (S.image e) (fun i => (σ i).embed e)) ↔
    ((n : WithTop ℕ) < remainingMapTime S σ)
  rw [remainingMapTime_gt_iff, remainingMapTime_gt_iff, remainingImage_embed_card]

theorem remainingMapMean_embed (p : PMF α) (hk : 0 < k) (e : α ↪ β) (S : Finset α) :
    remainingMapMean (p.map e) hk (S.image e) = remainingMapMean p hk S := by
  rw [remainingMapMean_eq_tsum_tail, remainingMapMean_eq_tsum_tail]
  exact tsum_congr (fun n => remainingMapTail_embed p hk e S n)

theorem meanMapCount_embed (p : PMF α) (hk : 0 < k) (e : α ↪ β) :
    meanMapCount (p.map e) k hk = meanMapCount p k hk := by
  rw [meanMapCount_forced_first, meanMapCount_forced_first, ← collisionBlockLaw_embed p hk e]
  congr 1
  rw [← pmf_tsum_map_observable (collisionBlockLaw p k hk) (fun B => B.embed e)
    (fun C => remainingMapMean (p.map e) hk C.word.toFinset)]
  simp only [CollisionBlock.seen_embed, remainingMapMean_embed]

theorem meanBlockLength_embed (p : PMF α) (hk : 0 < k) (e : α ↪ β) :
    meanBlockLength (p.map e) k hk = meanBlockLength p k hk := by
  rw [meanBlockLength_eq_tsum, meanBlockLength_eq_tsum]
  change (∑' C, collisionBlockLaw (p.map e) k hk C * (C.word.length : ℝ≥0∞)) =
    ∑' B, collisionBlockLaw p k hk B * (B.word.length : ℝ≥0∞)
  rw [← collisionBlockLaw_embed p hk e,
    ← pmf_tsum_map_observable (collisionBlockLaw p k hk) (fun B => B.embed e)
      (fun C => (C.word.length : ℝ≥0∞))]
  simp only [CollisionBlock.word_embed, List.length_map]

variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

theorem oracleCost_embed (p : PMF α) (hk : 0 < k) (e : α ↪ β) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream (p.map e)) =
      ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p := by
  rw [oracleCost_wald _ hk, oracleCost_wald _ hk, meanBlockLength_embed p hk e,
    meanMapCount_embed p hk e]

end ProbabilityPowering

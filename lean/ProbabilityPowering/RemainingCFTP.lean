import ProbabilityPowering.RemainingMapMean

set_option autoImplicit false

/-! # Remaining-map means and the actual backward CFTP stopping time

Only fixed-length distributional reversal is used. A first map is always
charged, including a one-label source. Finite supported images are allowed
inside an arbitrary countable ambient alphabet.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem CollisionBlock.image_eq_seen_of_subset (B : CollisionBlock α k) (S : Finset α)
    (hS : B.word.toFinset ⊆ S) : S.image B.toCollisionMap.eval = B.word.toFinset := by
  ext a
  constructor
  · rintro ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    have h : B.toCollisionMap.eval b ∈ Set.range B.toCollisionMap.eval := ⟨b, rfl⟩
    rw [B.image_eq_seen] at h
    exact h
  · intro ha
    exact Finset.mem_image.mpr ⟨a, hS ha, B.eval_of_mem_word (List.mem_toFinset.mp ha)⟩

theorem remainingImage_eq_forwardBlockImage (S : Finset α)
    (σ : ℕ → CollisionBlock α k) (hS : (σ 0).word.toFinset ⊆ S) (n : ℕ) :
    remainingImage S σ (n + 1) = forwardBlockImage σ n := by
  rw [remainingImage_head, (σ 0).image_eq_seen_of_subset S hS]
  rfl

variable [Countable α]
local instance remainingCFTPListMeasurable : MeasurableSpace (List (CollisionBlock α k)) := ⊤

theorem cftpTime_tail_forced_first (p : PMF α) (hk : 0 < k) (n : ℕ) :
    iidStream (collisionBlockLaw p k hk) {σ | (n + 1 : ℕ) < cftpTime σ} =
      ∑' B : CollisionBlock α k, (collisionBlockLaw p k hk) B *
        remainingMapTail p hk B.word.toFinset n := by
  rw [cftpTime_tail_eq_forwardImage]
  have he : {σ : ℕ → CollisionBlock α k | 1 < (forwardBlockImage σ n).card} =
      (fun σ => samples σ (n + 1)) ⁻¹' {w | 1 < (blockListImage w).card} := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, blockListImage_samples]
  rw [he, ← Measure.map_apply (measurable_samples_top (n + 1))
    MeasurableSpace.measurableSet_top, iidStream_samples_law,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top,
    iidList, PMF.toOuterMeasure_bind_apply]
  apply tsum_congr
  intro B
  rw [PMF.toOuterMeasure_map_apply, remainingMapTail_prefix]
  rfl

/-- Exact mean with the algorithm's mandatory first map, for every countable source. -/
theorem meanMapCount_forced_first (p : PMF α) (hk : 0 < k) :
    meanMapCount p k hk = 1 + ∑' B : CollisionBlock α k,
      (collisionBlockLaw p k hk) B * remainingMapMean p hk B.word.toFinset := by
  have he : (∑' n : ℕ, iidStream (collisionBlockLaw p k hk) {σ | (n : WithTop ℕ) < cftpTime σ}) =
      iidStream (collisionBlockLaw p k hk) {σ | (0 : WithTop ℕ) < cftpTime σ} +
      ∑' n : ℕ, iidStream (collisionBlockLaw p k hk) {σ | (n + 1 : ℕ) < cftpTime σ} :=
    tsum_eq_zero_add' ENNReal.summable
  rw [meanMapCount_eq_tsum_tail, he]
  have hzero : iidStream (collisionBlockLaw p k hk)
      {σ | (0 : WithTop ℕ) < cftpTime σ} = 1 := by simp only [cftpTime_pos, Set.setOf_true, measure_univ]
  rw [hzero]
  congr 1
  simp_rw [cftpTime_tail_forced_first]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro B
  rw [ENNReal.tsum_mul_left, remainingMapMean_eq_tsum_tail]
  rfl

theorem iidBlocks_ae_seen_subset (p : PMF α) (hk : 0 < k) (S : Finset α)
    (hp : p.support ⊆ (S : Set α)) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk), ∀ i, (σ i).word.toFinset ⊆ S := by
  filter_upwards [iidStream_ae_mem_support (collisionBlockLaw p k hk)] with σ hσ
  intro i a ha
  have hm : blockMass p (σ i) ≠ 0 := by
    simpa only [PMF.mem_support_iff, collisionBlockLaw_apply] using hσ i
  exact hp ((blockMass_ne_zero_iff p (σ i)).mp hm a (List.mem_toFinset.mp ha))

theorem cftpTime_tail_eq_remaining (p : PMF α) (hk : 0 < k) (S : Finset α)
    (hp : p.support ⊆ (S : Set α)) (n : ℕ) :
    iidStream (collisionBlockLaw p k hk) {σ | (n + 1 : ℕ) < cftpTime σ} =
      remainingMapTail p hk S (n + 1) := by
  rw [cftpTime_tail_eq_forwardImage, remainingMapTail]
  apply measure_congr
  filter_upwards [iidBlocks_ae_seen_subset p hk S hp] with σ hσ
  apply propext
  change (1 < (forwardBlockImage σ n).card) ↔ ((n + 1 : ℕ) < remainingMapTime S σ)
  rw [remainingMapTime_gt_iff, remainingImage_eq_forwardBlockImage S σ (hσ 0) n]

/-- For a support-containing image of size at least two, the actual backward
algorithm and forward remaining process have the same tail probabilities. -/
theorem cftpTime_tail_eq_remaining_of_card (p : PMF α) (hk : 0 < k) (S : Finset α)
    (hp : p.support ⊆ (S : Set α)) (hS : 2 ≤ S.card) (n : ℕ) :
    iidStream (collisionBlockLaw p k hk) {σ | (n : WithTop ℕ) < cftpTime σ} =
      remainingMapTail p hk S n := by
  cases n with
  | zero => simp [remainingMapTail_zero, cftpTime_pos, show 1 < S.card by omega]
  | succ n => exact cftpTime_tail_eq_remaining p hk S hp n

theorem meanMapCount_eq_remaining_of_card (p : PMF α) (hk : 0 < k) (S : Finset α)
    (hp : p.support ⊆ (S : Set α)) (hS : 2 ≤ S.card) :
    meanMapCount p k hk = remainingMapMean p hk S := by
  rw [meanMapCount_eq_tsum_tail, remainingMapMean_eq_tsum_tail]
  exact tsum_congr (fun n => cftpTime_tail_eq_remaining_of_card p hk S hp hS n)

end ProbabilityPowering

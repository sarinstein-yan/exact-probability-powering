import ProbabilityPowering.CollisionImageCard
import ProbabilityPowering.BinaryBoundary

set_option autoImplicit false

/-! # Actual remaining map count from a finite current image

Singletons require zero further maps. The stopping index retains infinity
on noncoalescing streams and uses the original collision maps throughout.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] {k : ℕ}

def remainingImage (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) : Finset α :=
  CollisionMap.forwardImage S ((samples σ n).map CollisionBlock.toCollisionMap)

@[simp] theorem remainingImage_zero (S : Finset α) (σ : ℕ → CollisionBlock α k) :
    remainingImage S σ 0 = S := by simp [remainingImage, CollisionMap.forwardImage]

theorem remainingImage_succ (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    remainingImage S σ (n + 1) = (remainingImage S σ n).image (σ n).toCollisionMap.eval := by
  rw [remainingImage, samples_succ, List.map_append, List.map_singleton,
    CollisionMap.forwardImage_snoc]
  rfl

theorem remainingImage_head (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    remainingImage S σ (n + 1) =
      remainingImage (S.image (σ 0).toCollisionMap.eval) (shiftStream σ 1) n := by
  rw [remainingImage, samples_succ_head, List.map_cons, CollisionMap.forwardImage]
  rfl

theorem remainingImage_card_antitone (S : Finset α) (σ : ℕ → CollisionBlock α k) :
    Antitone (fun n => (remainingImage S σ n).card) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [remainingImage_succ]
  exact (σ n).toCollisionMap.image_card_le _

theorem remainingImage_nonempty (S : Finset α) (hS : S.Nonempty)
    (σ : ℕ → CollisionBlock α k) (n : ℕ) : (remainingImage S σ n).Nonempty :=
  CollisionMap.forwardImage_nonempty S hS _

def remainingMapTime (S : Finset α) (σ : ℕ → CollisionBlock α k) : WithTop ℕ :=
  if h : ∃ n, (remainingImage S σ n).card ≤ 1 then (Nat.find h : ℕ) else ⊤

theorem remainingMapTime_le_iff (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    remainingMapTime S σ ≤ (n : ℕ) ↔ (remainingImage S σ n).card ≤ 1 := by
  unfold remainingMapTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      exact (remainingImage_card_antitone S σ hn).trans (Nat.find_spec h)
    · intro hn
      exact Nat.find_min' h hn
  · have hn : ¬ (remainingImage S σ n).card ≤ 1 := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem remainingMapTime_gt_iff (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (n : WithTop ℕ) < remainingMapTime S σ ↔ 1 < (remainingImage S σ n).card := by
  rw [lt_iff_not_ge, remainingMapTime_le_iff]
  omega

theorem remainingMapTime_eq_zero (S : Finset α) (σ : ℕ → CollisionBlock α k)
    (hS : S.card ≤ 1) : remainingMapTime S σ = 0 := by
  apply le_antisymm _ bot_le
  exact (remainingMapTime_le_iff S σ 0).mpr (by simpa using hS)

theorem remainingMapTime_tail_succ (S : Finset α) (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (n + 1 : ℕ) < remainingMapTime S σ ↔
      (n : WithTop ℕ) < remainingMapTime (S.image (σ 0).toCollisionMap.eval) (shiftStream σ 1) := by
  rw [remainingMapTime_gt_iff, remainingMapTime_gt_iff, remainingImage_head]

theorem remainingMapTime_le_first_constant (S : Finset α) (σ : ℕ → CollisionBlock α k) :
    remainingMapTime S σ ≤ rejectionTime constantCollisionEvent σ := by
  cases ht : rejectionTime constantCollisionEvent σ with
  | top => exact le_top
  | coe n =>
    obtain ⟨i, hi, hconst⟩ := (rejectionTime_le_iff constantCollisionEvent σ n).mp (le_of_eq ht)
    have hE : (σ i).toCollisionMap.exempt = ∅ := hconst
    have hc : (remainingImage S σ (i + 1)).card ≤ 1 := by
      rw [remainingImage_succ, (σ i).toCollisionMap.image_card_exact, hE, Finset.sdiff_empty]
      omega
    exact ((remainingMapTime_le_iff S σ (i + 1)).mpr hc).trans
      (WithTop.coe_le_coe.mpr (by omega : i + 1 ≤ n))

section Probability
variable [Countable α]
local instance remainingMapListMeasurable : MeasurableSpace (List (CollisionBlock α k)) := ⊤
local instance remainingMapFinsetMeasurable : MeasurableSpace (Finset α) := ⊤

theorem measurable_remainingImage (S : Finset α) (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => remainingImage S σ n) :=
  (measurable_of_countable (fun w : List (CollisionBlock α k) =>
    CollisionMap.forwardImage S (w.map CollisionBlock.toCollisionMap))).comp
      (measurable_samples_top n)

theorem remainingMapTime_isStoppingTime (S : Finset α) :
    IsStoppingTime (sampleFiltration (α := CollisionBlock α k)) (remainingMapTime S) := by
  intro n
  have he : {σ : ℕ → CollisionBlock α k | remainingMapTime S σ ≤ n} =
      (fun σ => samples σ n) ⁻¹'
        {w | (CollisionMap.forwardImage S (w.map CollisionBlock.toCollisionMap)).card ≤ 1} := by
    ext σ
    exact remainingMapTime_le_iff S σ n
  change MeasurableSet[MeasurableSpace.comap (fun σ : ℕ → CollisionBlock α k => samples σ n) ⊤]
    {σ | remainingMapTime S σ ≤ n}
  rw [he]
  exact ⟨_, trivial, rfl⟩

theorem measurableSet_remainingMapTime_tail (S : Finset α) (n : ℕ) :
    MeasurableSet {σ : ℕ → CollisionBlock α k | (n : WithTop ℕ) < remainingMapTime S σ} := by
  simpa only [Set.compl_setOf, not_le] using
    (measurableSet_of_filtration (remainingMapTime_isStoppingTime S n)).compl

def remainingMapMean (p : PMF α) (hk : 0 < k) (S : Finset α) : ℝ≥0∞ :=
  ∫⁻ σ, ENat.toENNReal (remainingMapTime S σ) ∂iidStream (collisionBlockLaw p k hk)

theorem remainingMapMean_le (p : PMF α) (hk : 0 < k) (S : Finset α) :
    remainingMapMean p hk S ≤ (powerSum p k)⁻¹ := by
  calc
    _ ≤ ∫⁻ σ, ENat.toENNReal (rejectionTime constantCollisionEvent σ)
        ∂iidStream (collisionBlockLaw p k hk) :=
      lintegral_mono (fun σ => ENat.toENNReal_mono (remainingMapTime_le_first_constant S σ))
    _ = _ := by rw [iidStream_rejection_mean, collisionBlockLaw_constant_probability]

theorem remainingMapMean_ne_top (p : PMF α) (hk : 0 < k) (S : Finset α) :
    remainingMapMean p hk S ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (powerSum_ne_zero p k))
    (remainingMapMean_le p hk S)

theorem iidBlocks_ae_remainingMapTime_finite (p : PMF α) (hk : 0 < k) (S : Finset α) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk), remainingMapTime S σ ≠ ⊤ := by
  filter_upwards [iidStream_ae_rejection_finite (collisionBlockLaw p k hk) constantCollisionEvent
    (by rw [collisionBlockLaw_constant_probability]; exact powerSum_ne_zero p k)] with σ hσ
  exact ne_top_of_le_ne_top hσ (remainingMapTime_le_first_constant S σ)

theorem remainingMapMean_eq_tsum_tail (p : PMF α) (hk : 0 < k) (S : Finset α) :
    remainingMapMean p hk S = ∑' n : ℕ,
      iidStream (collisionBlockLaw p k hk) {σ | (n : WithTop ℕ) < remainingMapTime S σ} := by
  rw [remainingMapMean]
  simp_rw [← tsum_requestIndicator (remainingMapTime S)]
  rw [lintegral_tsum (fun n =>
    (measurable_requestIndicator (remainingMapTime_isStoppingTime S) n).aemeasurable)]
  apply tsum_congr
  intro n
  have he : requestIndicator (remainingMapTime (k := k) S) n =
      ({σ : ℕ → CollisionBlock α k | (n : WithTop ℕ) < remainingMapTime S σ}).indicator
        (fun _ => (1 : ℝ≥0∞)) := by
    funext σ
    simp [requestIndicator, Set.indicator]
  rw [he, lintegral_indicator_const (measurableSet_remainingMapTime_tail S n) 1, one_mul]

theorem remainingMapMean_zero (p : PMF α) (hk : 0 < k) (S : Finset α) (hS : S.card ≤ 1) :
    remainingMapMean p hk S = 0 := by
  simp only [remainingMapMean, remainingMapTime_eq_zero S _ hS, ENat.toENNReal_zero, lintegral_zero]

theorem remainingMapTime_real_integrable (p : PMF α) (hk : 0 < k) (S : Finset α) :
    Integrable (fun σ => (ENat.toENNReal (remainingMapTime S σ)).toReal)
      (iidStream (collisionBlockLaw p k hk)) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal (remainingMapTime_isStoppingTime S)).aemeasurable
    (remainingMapMean_ne_top p hk S)

end Probability
end ProbabilityPowering

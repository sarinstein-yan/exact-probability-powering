import ProbabilityPowering.ImageIteration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false

/-!
# Fixed-length reversal and the backward stopping-time tail

The laws of finite images agree at each deterministic length. No equality of
the full forward and backward image processes on a common path is asserted.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem blockListImage_range (Bs : List (CollisionBlock α k)) (hne : Bs ≠ []) :
    Set.range (CollisionMap.forward (Bs.map CollisionBlock.toCollisionMap)) =
      (blockListImage Bs : Set α) := by
  cases Bs with
  | nil => contradiction
  | cons B Bs => exact CollisionMap.range_forward_blocks B Bs

theorem blockListImage_nonempty (Bs : List (CollisionBlock α k)) (hne : Bs ≠ []) :
    (blockListImage Bs).Nonempty := by
  cases Bs with
  | nil => contradiction
  | cons B Bs =>
    exact CollisionMap.forwardImage_nonempty _ ⟨B.winner, by simp [CollisionBlock.word]⟩ _

def backwardBlockImage (σ : ℕ → CollisionBlock α k) (n : ℕ) : Finset α :=
  blockListImage (samples σ (n + 1)).reverse

theorem backwardBlockImage_range (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    Set.range (CollisionMap.backward ((samples σ (n + 1)).map CollisionBlock.toCollisionMap)) =
      (backwardBlockImage σ n : Set α) := by
  have hne : (samples σ (n + 1)).reverse ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  have hr := blockListImage_range (samples σ (n + 1)).reverse hne
  simpa only [CollisionMap.forward, List.map_reverse, List.reverse_reverse, backwardBlockImage] using hr

theorem backwardBlockImage_nonempty (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (backwardBlockImage σ n).Nonempty := by
  apply blockListImage_nonempty
  intro h
  have hl := congrArg List.length h
  simp at hl

omit [DecidableEq α] in
theorem constant_iff_range_card_one (f : α → α) (S : Finset α) (hS : S.Nonempty)
    (hr : Set.range f = (S : Set α)) : (∃ y, ∀ x, f x = y) ↔ S.card = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    have hsub : S ⊆ {y} := by
      intro a ha
      have ha' : a ∈ Set.range f := by rw [hr]; exact ha
      obtain ⟨x, rfl⟩ := ha'
      simp [hy x]
    have hle := Finset.card_le_card hsub
    have hpos := Finset.card_pos.mpr hS
    simp only [Finset.card_singleton] at hle
    omega
  · intro h
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
    refine ⟨y, fun x => ?_⟩
    have hx : f x ∈ (S : Set α) := by rw [← hr]; exact Set.mem_range_self x
    simpa only [hy, Finset.coe_singleton, Set.mem_singleton_iff] using hx

theorem cftpTime_le_iff_backwardImage_card (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    cftpTime σ ≤ (n + 1 : ℕ) ↔ (backwardBlockImage σ n).card = 1 := by
  rw [← constant_iff_range_card_one _ _ (backwardBlockImage_nonempty σ n) (backwardBlockImage_range σ n)]
  exact ⟨constant_of_cftpTime_le σ (n + 1), cftpTime_le_of_constant σ (n + 1) (by omega)⟩

theorem cftpTime_gt_iff_backwardImage_card (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (n + 1 : ℕ) < cftpTime σ ↔ 1 < (backwardBlockImage σ n).card := by
  rw [lt_iff_not_ge, cftpTime_le_iff_backwardImage_card]
  have hpos := Finset.card_pos.mpr (backwardBlockImage_nonempty σ n)
  omega

section ReverseLaw

variable {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
local instance : MeasurableSpace (List β) := ⊤

theorem iidStream_reverse_samples_law (p : PMF β) (n : ℕ) :
    (iidStream p).map (fun σ => (samples σ n).reverse) = (iidList p n).toMeasure := by
  change (iidStream p).map (List.reverse ∘ (fun σ => samples σ n)) = _
  rw [← Measure.map_map (measurable_of_countable List.reverse) (measurable_samples_top n),
    iidStream_samples_law, PMF.toMeasure_map List.reverse _ (measurable_of_countable List.reverse),
    iidList_reverse]

end ReverseLaw

variable [Countable α]
local instance : MeasurableSpace (Finset α) := ⊤
local instance : MeasurableSpace (List (CollisionBlock α k)) := ⊤

theorem measurable_backwardBlockImage (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => backwardBlockImage σ n) :=
  ((measurable_of_countable blockListImage).comp (measurable_of_countable List.reverse)).comp
    (measurable_samples_top (n + 1))

theorem backwardBlockImage_law (p : PMF α) (hk : 0 < k) (n : ℕ) :
    (iidStream (collisionBlockLaw p k hk)).map (fun σ => backwardBlockImage σ n) =
      (iidStream (collisionBlockLaw p k hk)).map (fun σ => forwardBlockImage σ n) := by
  let r := collisionBlockLaw p k hk
  have hm : Measurable (fun σ : ℕ → CollisionBlock α k => (samples σ (n + 1)).reverse) :=
    (measurable_of_countable List.reverse).comp (measurable_samples_top (n + 1))
  calc
    (iidStream r).map (fun σ => backwardBlockImage σ n) =
        ((iidStream r).map (fun σ => (samples σ (n + 1)).reverse)).map blockListImage := by
      rw [Measure.map_map (measurable_of_countable blockListImage) hm]
      rfl
    _ = (iidList r (n + 1)).toMeasure.map blockListImage := by rw [iidStream_reverse_samples_law]
    _ = ((iidStream r).map (fun σ => samples σ (n + 1))).map blockListImage := by
      rw [iidStream_samples_law]
    _ = (iidStream r).map (fun σ => forwardBlockImage σ n) := by
      rw [Measure.map_map (measurable_of_countable blockListImage) (measurable_samples_top (n + 1))]
      congr 1
      funext σ
      exact blockListImage_samples σ n

theorem cftpTime_tail_eq_forwardImage (p : PMF α) (hk : 0 < k) (n : ℕ) :
    iidStream (collisionBlockLaw p k hk) {σ | (n + 1 : ℕ) < cftpTime σ} =
      iidStream (collisionBlockLaw p k hk) {σ | 1 < (forwardBlockImage σ n).card} := by
  have he : {σ : ℕ → CollisionBlock α k | (n + 1 : ℕ) < cftpTime σ} =
      {σ | 1 < (backwardBlockImage σ n).card} := by
    ext σ
    exact cftpTime_gt_iff_backwardImage_card σ n
  let E : Set (Finset α) := {S | 1 < S.card}
  have hE : MeasurableSet E := MeasurableSpace.measurableSet_top
  rw [he]
  change iidStream (collisionBlockLaw p k hk) ((fun σ => backwardBlockImage σ n) ⁻¹' E) = _
  rw [← Measure.map_apply (measurable_backwardBlockImage n) hE, backwardBlockImage_law,
    Measure.map_apply (measurable_forwardBlockImage n) hE]
  rfl

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem cftpTime_geometric_tail (p : PMF α) (hk : 2 ≤ k) (l : ℕ) :
    iidStream (collisionBlockLaw p k (by omega)) {σ | (k + l : ℕ) < cftpTime σ} ≤
      min 1 ((((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) *
        ENNReal.ofReal (pairContractionRho k) ^ l) := by
  apply le_min prob_le_one
  have he : k + l = (k - 1 + l) + 1 := by omega
  rw [he, cftpTime_tail_eq_forwardImage]
  apply le_trans _ (forwardBlockImage_geometric_mean_le p hk l)
  apply meas_le_lintegral₀ (measurable_forwardBlockImage_excess (k - 1 + l)).aemeasurable
  intro σ hσ
  have hnat : 1 ≤ (forwardBlockImage σ (k - 1 + l)).card - 1 := by
    change 1 < (forwardBlockImage σ (k - 1 + l)).card at hσ
    omega
  exact_mod_cast hnat

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem measurableSet_cftpTime_tail (n : ℕ) :
    MeasurableSet {σ : ℕ → CollisionBlock α k | (n : ℕ) < cftpTime σ} := by
  simpa only [Set.compl_setOf, not_le] using
    (measurableSet_of_filtration (cftpTime_isStoppingTime (α := α) (k := k) n)).compl

theorem oracle_cftpTime_geometric_tail (p : PMF α) (hk : 2 ≤ k) (l : ℕ) :
    iidStream p {ω | (k + l : ℕ) < cftpTime (decodedBlocks k (by omega) ω)} ≤
      min 1 ((((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) *
        ENNReal.ofReal (pairContractionRho k) ^ l) := by
  have h := cftpTime_geometric_tail p hk l
  rw [← decodedBlocks_law p (by omega),
    Measure.map_apply (measurable_decodedBlocks (by omega)) (measurableSet_cftpTime_tail (k + l))] at h
  exact h

end ProbabilityPowering

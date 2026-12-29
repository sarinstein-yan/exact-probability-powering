import ProbabilityPowering.PredictableCost
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# One early-abort group-rejection trial

Observation j+1 is requested precisely when j < k and the first j labels
are all equal. Thus the first mismatch is charged and ends the trial.
The trial definitions do not use the source probability mass function.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*}

def groupConstantPrefix (n : ℕ) (ω : ℕ → α) : Prop :=
  ∀ i < n, ω i = ω 0

theorem groupConstantPrefix_mono (ω : ℕ → α) {m n : ℕ} (hmn : m ≤ n)
    (h : groupConstantPrefix n ω) : groupConstantPrefix m ω :=
  fun i hi => h i (hi.trans_le hmn)

@[simp] theorem groupConstantPrefix_zero (ω : ℕ → α) : groupConstantPrefix 0 ω := by
  intro i hi
  omega

@[simp] theorem groupConstantPrefix_one (ω : ℕ → α) : groupConstantPrefix 1 ω := by
  intro i hi
  have he : i = 0 := by omega
  simp [he]

def groupTrialCalls (k : ℕ) (ω : ℕ → α) : ℕ :=
  ∑ j ∈ Finset.range k, if groupConstantPrefix j ω then 1 else 0

theorem groupTrialCalls_succ (k : ℕ) (ω : ℕ → α) :
    groupTrialCalls (k + 1) ω =
      groupTrialCalls k ω + if groupConstantPrefix k ω then 1 else 0 := by
  exact Finset.sum_range_succ _ _

theorem groupTrialCalls_eq_of_constant (k : ℕ) (ω : ℕ → α)
    (h : groupConstantPrefix k ω) : groupTrialCalls k ω = k := by
  unfold groupTrialCalls
  have he : ∀ j ∈ Finset.range k, groupConstantPrefix j ω :=
    fun j hj => groupConstantPrefix_mono ω (Finset.mem_range.mp hj).le h
  simp only [Finset.sum_ite_of_true he]
  simp

/-- Exactly the observations requested by the early-abort procedure. -/
theorem groupTrialCalls_gt_iff (k j : ℕ) (ω : ℕ → α) :
    j < groupTrialCalls k ω ↔ j < k ∧ groupConstantPrefix j ω := by
  induction k with
  | zero => simp [groupTrialCalls]
  | succ k ih =>
    rw [groupTrialCalls_succ]
    by_cases hk : groupConstantPrefix k ω
    · rw [if_pos hk, groupTrialCalls_eq_of_constant k ω hk]
      constructor
      · intro hj
        exact ⟨hj, groupConstantPrefix_mono ω (by omega) hk⟩
      · exact And.left
    · rw [if_neg hk, Nat.add_zero, ih]
      constructor
      · rintro ⟨hj, hc⟩
        exact ⟨by omega, hc⟩
      · rintro ⟨hj, hc⟩
        refine ⟨?_, hc⟩
        by_contra! hge
        have he : j = k := by omega
        exact hk (he ▸ hc)

theorem groupTrialCalls_le (k : ℕ) (ω : ℕ → α) : groupTrialCalls k ω ≤ k := by
  by_contra! h
  exact (Nat.lt_irrefl k) ((groupTrialCalls_gt_iff k k ω).mp h).1

theorem groupTrialCalls_pos {k : ℕ} (hk : 0 < k) (ω : ℕ → α) :
    0 < groupTrialCalls k ω :=
  (groupTrialCalls_gt_iff k 0 ω).mpr ⟨hk, groupConstantPrefix_zero ω⟩

def groupTrialWord (k : ℕ) (ω : ℕ → α) : List α :=
  samples ω (groupTrialCalls k ω)

theorem mem_group_replicate_prefix (k : ℕ) (a : α) (ω : ℕ → α) :
    ω ∈ prefixEvent (List.replicate k a) ↔ ∀ i < k, ω i = a := by
  simp [prefixEvent]

theorem groupConstantPrefix_iff_union {k : ℕ} (hk : 0 < k) (ω : ℕ → α) :
    groupConstantPrefix k ω ↔ ω ∈ ⋃ a, prefixEvent (List.replicate k a) := by
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨ω 0, (mem_group_replicate_prefix k (ω 0) ω).mpr h⟩
  · intro h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
    have hs := (mem_group_replicate_prefix k a ω).mp ha
    intro i hi
    exact (hs i hi).trans (hs 0 hk).symm

theorem groupTrialWord_eq_replicate {k : ℕ} (hk : 0 < k) (a : α) (ω : ℕ → α) :
    groupTrialWord k ω = List.replicate k a ↔
      ω ∈ prefixEvent (List.replicate k a) := by
  constructor
  · intro h
    have hl : groupTrialCalls k ω = k := by
      simpa [groupTrialWord] using congrArg List.length h
    exact (mem_prefixEvent_iff ω _).mpr (by simpa [groupTrialWord, hl] using h)
  · intro h
    have hc : groupConstantPrefix k ω := (groupConstantPrefix_iff_union hk ω).mpr
      (Set.mem_iUnion.mpr ⟨a, h⟩)
    simpa [groupTrialWord, groupTrialCalls_eq_of_constant k ω hc] using
      (mem_prefixEvent_iff ω _).mp h

theorem groupConstantPrefix_congr (n : ℕ) (ω η : ℕ → α)
    (h : ∀ i < n, ω i = η i) :
    groupConstantPrefix n ω ↔ groupConstantPrefix n η := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    constructor
    · intro hc i hi
      rw [← h i hi, ← h 0 hn0]
      exact hc i hi
    · intro hc i hi
      rw [h i hi, h 0 hn0]
      exact hc i hi

/-- The decoder depends only on the observations it actually consumes. -/
theorem groupTrialWord_eq_of_prefix {k : ℕ} (hk : 0 < k) (ω η : ℕ → α)
    (h : ω ∈ prefixEvent (groupTrialWord k η)) :
    groupTrialWord k ω = groupTrialWord k η := by
  let L := groupTrialCalls k η
  have hL : 0 < L := groupTrialCalls_pos hk η
  have hLk : L ≤ k := groupTrialCalls_le k η
  have ha : ∀ i < L, ω i = η i := by
    intro i hi
    have hp := h i (by simpa [groupTrialWord, L] using hi)
    exact hp.trans (samples_getElem η (groupTrialCalls k η) i hi)
  have hc (j : ℕ) (hj : j ≤ L) :
      groupConstantPrefix j ω ↔ groupConstantPrefix j η :=
    groupConstantPrefix_congr j ω η (fun i hi => ha i (hi.trans_le hj))
  have hlower : L ≤ groupTrialCalls k ω := by
    have hi : L - 1 < L := by omega
    have ht := (groupTrialCalls_gt_iff k (L - 1) η).mp hi
    have hf := (groupTrialCalls_gt_iff k (L - 1) ω).mpr
      ⟨ht.1, (hc (L - 1) (by omega)).mpr ht.2⟩
    omega
  have hupper : groupTrialCalls k ω ≤ L := by
    by_contra! hlt
    have ht := (groupTrialCalls_gt_iff k L ω).mp hlt
    have hf := (groupTrialCalls_gt_iff k L η).mpr ⟨ht.1, (hc L le_rfl).mp ht.2⟩
    exact (Nat.lt_irrefl L) hf
  have hlen : groupTrialCalls k ω = L := Nat.le_antisymm hupper hlower
  have hp := (mem_prefixEvent_iff ω (groupTrialWord k η)).mp h
  simpa [groupTrialWord, hlen, L] using hp

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurableSet_groupConstantPrefix (n : ℕ) :
    MeasurableSet {ω : ℕ → α | groupConstantPrefix n ω} := by
  have he : {ω : ℕ → α | groupConstantPrefix n ω} =
      ⋂ (i : ℕ) (_hi : i < n), {ω | ω i = ω 0} := by
    ext ω
    simp [groupConstantPrefix]
  rw [he]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply 0)))

theorem measurable_groupTrialCalls (k : ℕ) :
    Measurable (groupTrialCalls (α := α) k) := by
  unfold groupTrialCalls
  exact Finset.measurable_sum _ (fun j _ =>
    Measurable.ite (measurableSet_groupConstantPrefix j) measurable_const measurable_const)

omit [Countable α] in
theorem iidStream_group_accept_label (p : PMF α) {k : ℕ} (hk : 0 < k) (a : α) :
    iidStream p {ω | groupTrialWord k ω = List.replicate k a} = p a ^ k := by
  have he : {ω : ℕ → α | groupTrialWord k ω = List.replicate k a} =
      prefixEvent (List.replicate k a) := by
    ext ω
    exact groupTrialWord_eq_replicate hk a ω
  rw [he, iidStream_prefixEvent, wordWeight_replicate]

theorem iidStream_groupConstantPrefix (p : PMF α) {k : ℕ} (hk : 0 < k) :
    iidStream p {ω | groupConstantPrefix k ω} = powerSum p k := by
  have he : {ω : ℕ → α | groupConstantPrefix k ω} =
      ⋃ a, prefixEvent (List.replicate k a) := by
    ext ω
    exact groupConstantPrefix_iff_union hk ω
  have hd : Pairwise (fun a b : α => Disjoint (prefixEvent (List.replicate k a))
      (prefixEvent (List.replicate k b))) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (((mem_group_replicate_prefix k a ω).mp ha 0 hk).symm.trans
      ((mem_group_replicate_prefix k b ω).mp hb 0 hk))
  rw [he, measure_iUnion hd (fun a => measurableSet_prefixEvent (List.replicate k a))]
  simp only [iidStream_prefixEvent, wordWeight_replicate, powerSum]

theorem iidStream_groupTrialCalls_sum (p : PMF α) (k : ℕ) :
    (∫⁻ ω, (groupTrialCalls k ω : ℝ≥0∞) ∂iidStream p) =
      ∑ j ∈ Finset.range k, if j = 0 then 1 else powerSum p j := by
  have hcast : ∀ ω : ℕ → α, (groupTrialCalls k ω : ℝ≥0∞) =
      ∑ j ∈ Finset.range k, if groupConstantPrefix j ω then (1 : ℝ≥0∞) else 0 := by
    intro ω
    simp [groupTrialCalls]
  simp_rw [hcast]
  rw [lintegral_finset_sum _ (fun j _ =>
    Measurable.ite (measurableSet_groupConstantPrefix j) measurable_const measurable_const)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    simp
  · rw [if_neg hj]
    have he : (fun ω : ℕ → α => if groupConstantPrefix j ω then (1 : ℝ≥0∞) else 0) =
        ({ω | groupConstantPrefix j ω}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      rfl
    rw [he, lintegral_indicator_const (measurableSet_groupConstantPrefix j) 1, one_mul]
    exact iidStream_groupConstantPrefix p (Nat.pos_of_ne_zero hj)

/-- Manuscript trial length: 2 + S_2 + ... + S_(k-1), including the first mismatch. -/
theorem iidStream_groupTrialCalls_mean (p : PMF α) {k : ℕ} (hk : 2 ≤ k) :
    (∫⁻ ω, (groupTrialCalls k ω : ℝ≥0∞) ∂iidStream p) =
      2 + ∑ j ∈ Finset.range (k - 2), powerSum p (j + 2) := by
  rw [iidStream_groupTrialCalls_sum]
  have he : k = 2 + (k - 2) := by omega
  conv_lhs => rw [he, Finset.sum_range_add]
  simp [Finset.sum_range_succ, powerSum, p.tsum_coe, Nat.add_comm]
  norm_num

end Probability
end ProbabilityPowering

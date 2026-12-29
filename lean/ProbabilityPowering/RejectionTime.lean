import ProbabilityPowering.PredictableCost
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# First acceptance in an IID sequence of trials

The time includes the accepted trial. Rejected trials and their costs remain
charged. The stopping rule uses only the success set, not the source law.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {β : Type*}

def rejectionTime (S : Set β) (ω : ℕ → β) : WithTop ℕ :=
  if h : ∃ n, ω n ∈ S then (Nat.find h + 1 : ℕ) else ⊤

theorem rejectionTime_gt_iff (S : Set β) (ω : ℕ → β) (n : ℕ) :
    (n : WithTop ℕ) < rejectionTime S ω ↔ ∀ i < n, ω i ∉ S := by
  unfold rejectionTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn i hi
      exact Nat.find_min h (by omega)
    · intro hn
      have hs := Nat.find_spec h
      by_contra! hle
      exact hn (Nat.find h) (by omega) hs
  · constructor
    · intro _ i _ hi
      exact h ⟨i, hi⟩
    · intro _
      exact WithTop.coe_lt_top n

theorem rejectionTime_le_iff (S : Set β) (ω : ℕ → β) (n : ℕ) :
    rejectionTime S ω ≤ n ↔ ∃ i < n, ω i ∈ S := by
  rw [← not_lt, rejectionTime_gt_iff]
  push_neg
  rfl

theorem rejectionTime_ne_top_iff (S : Set β) (ω : ℕ → β) :
    rejectionTime S ω ≠ ⊤ ↔ ∃ n, ω n ∈ S := by
  unfold rejectionTime
  split_ifs with h <;> simp [h]

theorem rejectionTime_pos (S : Set β) (ω : ℕ → β) :
    0 < rejectionTime S ω := by
  unfold rejectionTime
  split_ifs <;> simp

def rejectionStepEvent (S A : Set β) (n : ℕ) : Set (ℕ → β) :=
  {ω | (∀ i < n, ω i ∉ S) ∧ ω n ∈ A}

def rejectionOutputEvent (S A : Set β) : Set (ℕ → β) :=
  ⋃ n, rejectionStepEvent S (S ∩ A) n

/-- The selected trial. The first trial is only a total-function default on
the nontermination event, which has probability zero when acceptance is positive. -/
def rejectionSelected (S : Set β) (ω : ℕ → β) : β :=
  if h : ∃ n, ω n ∈ S then ω (Nat.find h) else ω 0

theorem rejectionSelected_mem_iff (S A : Set β) (ω : ℕ → β)
    (h : ∃ n, ω n ∈ S) :
    rejectionSelected S ω ∈ A ↔ ω ∈ rejectionOutputEvent S A := by
  simp only [rejectionSelected, dif_pos h, rejectionOutputEvent, Set.mem_iUnion]
  constructor
  · intro ha
    exact ⟨Nat.find h, fun i hi => Nat.find_min h hi, Nat.find_spec h, ha⟩
  · rintro ⟨n, hn, hs, ha⟩
    have he : Nat.find h = n := by
      apply Nat.le_antisymm (Nat.find_min' h hs)
      by_contra! hlt
      exact hn (Nat.find h) hlt (Nat.find_spec h)
    simpa only [he] using ha

theorem rejectionSelected_preimage (S A : Set β) :
    rejectionSelected S ⁻¹' A = rejectionOutputEvent S A ∪
      ({ω | ¬ ∃ n, ω n ∈ S} ∩ {ω | ω 0 ∈ A}) := by
  ext ω
  by_cases h : ∃ n, ω n ∈ S
  · simpa only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
      Set.mem_setOf_eq, h, not_true_eq_false, false_and, or_false] using
      rejectionSelected_mem_iff S A ω h
  · have he : ω ∉ rejectionOutputEvent S A := by
      intro hmem
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      exact h ⟨n, hn.2.1⟩
    simp [Set.mem_preimage, rejectionSelected, h, he]
    intro _ n hn
    exact h ⟨n, hn⟩

theorem rejectionStepEvents_disjoint (S A : Set β) :
    Pairwise (fun n m => Disjoint (rejectionStepEvent S (S ∩ A) n)
      (rejectionStepEvent S (S ∩ A) m)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  rintro ω ⟨hn, hsn, _⟩ ⟨hm, hsm, _⟩
  rcases lt_or_gt_of_ne hnm with h | h
  · exact hm n h hsn
  · exact hn m h hsm

theorem rejectionStepEvent_eq_pi (S A : Set β) (n : ℕ) :
    rejectionStepEvent S A n =
      Set.pi (Finset.range (n + 1)) (fun i => if i = n then A else Sᶜ) := by
  ext ω
  simp only [rejectionStepEvent, Set.mem_setOf_eq, Set.mem_pi,
    Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨h, ha⟩ i hi
    by_cases hin : i = n
    · simpa [hin] using ha
    · simpa [hin] using h i (by omega)
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      simpa [show i ≠ n by omega] using h i (by omega)
    · simpa using h n (by omega)

section Probability

variable [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

theorem rejectionTime_isStoppingTime (S : Set β) :
    IsStoppingTime (sampleFiltration (α := β)) (rejectionTime S) := by
  intro n
  have heq : {ω : ℕ → β | rejectionTime S ω ≤ n} =
      (fun ω => samples ω n) ⁻¹' {w : List β | ∃ a ∈ w, a ∈ S} := by
    ext ω
    rw [Set.mem_setOf_eq, rejectionTime_le_iff]
    simp only [Set.mem_preimage, Set.mem_setOf_eq, samples, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi, hS⟩
      exact ⟨ω i, ⟨⟨i, hi⟩, rfl⟩, hS⟩
    · rintro ⟨a, ⟨i, rfl⟩, ha⟩
      exact ⟨i.val, i.isLt, ha⟩
  change MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → β => samples ω n) ⊤]
    {ω | rejectionTime S ω ≤ n}
  rw [heq]
  exact ⟨{w : List β | ∃ a ∈ w, a ∈ S}, trivial, rfl⟩

theorem measurableSet_rejectionStepEvent (S A : Set β) (n : ℕ) :
    MeasurableSet (rejectionStepEvent S A n) := by
  rw [rejectionStepEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => Set.to_countable _ |>.measurableSet)

theorem measurableSet_rejectionOutputEvent (S A : Set β) :
    MeasurableSet (rejectionOutputEvent S A) :=
  MeasurableSet.iUnion (fun n => measurableSet_rejectionStepEvent S (S ∩ A) n)

theorem iidStream_rejection_tail (r : PMF β) (S : Set β) (n : ℕ) :
    iidStream r {ω | (n : WithTop ℕ) < rejectionTime S ω} =
      r.toMeasure Sᶜ ^ n := by
  have heq : {ω : ℕ → β | (n : WithTop ℕ) < rejectionTime S ω} =
      Set.pi (Finset.range n) (fun _ => Sᶜ) := by
    ext ω
    simp [rejectionTime_gt_iff, Set.mem_pi]
  rw [heq, iidStream, Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet)]
  simp

theorem iidStream_rejection_step (r : PMF β) (S A : Set β) (n : ℕ) :
    iidStream r (rejectionStepEvent S A n) = r.toMeasure Sᶜ ^ n * r.toMeasure A := by
  rw [rejectionStepEvent_eq_pi, iidStream,
    Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet),
    Finset.prod_range_succ]
  simp only [ite_true]
  congr 1
  calc
    (∏ i ∈ Finset.range n, r.toMeasure (if i = n then A else Sᶜ)) =
        ∏ _i ∈ Finset.range n, r.toMeasure Sᶜ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
    _ = _ := by simp

theorem iidStream_rejection_mean (r : PMF β) (S : Set β) :
    (∫⁻ ω, ENat.toENNReal (rejectionTime S ω) ∂iidStream r) =
      (r.toMeasure S)⁻¹ := by
  simp_rw [← tsum_requestIndicator (rejectionTime S)]
  rw [lintegral_tsum (fun n => (measurable_requestIndicator
    (rejectionTime_isStoppingTime S) n).aemeasurable)]
  have he (n : ℕ) : requestIndicator (rejectionTime S) n =
      ({ω : ℕ → β | (n : WithTop ℕ) < rejectionTime S ω}).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    simp [requestIndicator, Set.indicator]
  simp_rw [he]
  have hm (n : ℕ) : MeasurableSet {ω : ℕ → β | (n : WithTop ℕ) < rejectionTime S ω} := by
    simpa only [Set.compl_setOf, not_le] using
      (measurableSet_of_filtration (rejectionTime_isStoppingTime S n)).compl
  simp_rw [lintegral_indicator_const (hm _) 1, one_mul, iidStream_rejection_tail]
  rw [ENNReal.tsum_geometric]
  congr 1
  rw [prob_compl_eq_one_sub (Set.to_countable S).measurableSet,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

theorem iidStream_rejection_output (r : PMF β) (S A : Set β) :
    iidStream r (rejectionOutputEvent S A) = r.toMeasure (S ∩ A) / r.toMeasure S := by
  rw [rejectionOutputEvent, measure_iUnion (rejectionStepEvents_disjoint S A)
    (fun n => measurableSet_rejectionStepEvent S (S ∩ A) n)]
  simp_rw [iidStream_rejection_step]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have he : 1 - r.toMeasure Sᶜ = r.toMeasure S := by
    rw [prob_compl_eq_one_sub (Set.to_countable S).measurableSet,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [he, div_eq_mul_inv, mul_comm]

theorem iidStream_rejection_totalCost (r : PMF β) (S : Set β) (g : β → ℝ≥0∞) :
    (∫⁻ ω, stoppedCost g (rejectionTime S) ω ∂iidStream r) =
      (∫⁻ b, g b ∂r.toMeasure) / r.toMeasure S := by
  rw [iidStream_lintegral_stoppedCost r g (rejectionTime_isStoppingTime S),
    iidStream_rejection_mean, div_eq_mul_inv]

theorem iidStream_ae_rejection_finite (r : PMF β) (S : Set β)
    (hS : r.toMeasure S ≠ 0) :
    ∀ᵐ ω ∂iidStream r, rejectionTime S ω ≠ ⊤ := by
  have hm : (∫⁻ ω, ENat.toENNReal (rejectionTime S ω) ∂iidStream r) ≠ ⊤ := by
    rw [iidStream_rejection_mean]
    exact ENNReal.inv_ne_top.mpr hS
  filter_upwards [ae_lt_top
    (measurable_stoppingTimeENNReal (rejectionTime_isStoppingTime S)) hm] with ω hω
  intro ht
  simp [ht] at hω

theorem measurable_rejectionSelected (S : Set β) : Measurable (rejectionSelected S) := by
  intro A _
  rw [rejectionSelected_preimage]
  apply (measurableSet_rejectionOutputEvent S A).union
  apply MeasurableSet.inter
  · have he : {ω : ℕ → β | ¬ ∃ n, ω n ∈ S} =
        (⋃ n, (fun ω : ℕ → β => ω n) ⁻¹' S)ᶜ := by
      ext ω
      simp
    rw [he]
    exact (MeasurableSet.iUnion (fun n =>
      (Set.to_countable S).measurableSet.preimage (measurable_pi_apply n))).compl
  · exact (Set.to_countable A).measurableSet.preimage (measurable_pi_apply 0)

theorem iidStream_rejectionSelected_probability (r : PMF β) (S A : Set β)
    (hS : r.toMeasure S ≠ 0) :
    iidStream r {ω | rejectionSelected S ω ∈ A} =
      r.toMeasure (S ∩ A) / r.toMeasure S := by
  rw [← iidStream_rejection_output]
  apply measure_congr
  filter_upwards [iidStream_ae_rejection_finite r S hS] with ω hω
  exact propext (rejectionSelected_mem_iff S A ω
    ((rejectionTime_ne_top_iff S ω).mp hω))

end Probability
end ProbabilityPowering

import ProbabilityPowering.ConstantBlock
import ProbabilityPowering.RandomMapLaw
import ProbabilityPowering.StreamWords

set_option autoImplicit false

/-!
# Exact law of the eventually constant backward composition

At every fixed time the event of a constant image {y} has probability at most
q(y), by the stationary coupling. These events increase with time. Qualitative
coalescence makes their limits a probability law, which therefore equals q.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*}

theorem pmf_eq_of_pointwise_le (p q : PMF α) (h : ∀ x, p x ≤ q x) : p = q := by
  letI : MeasurableSpace α := ⊤
  apply PMF.toMeasure_injective
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro s hs
  rw [p.toMeasure_apply hs, q.toMeasure_apply hs]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ s
  · simpa only [Set.indicator_of_mem hx] using h x
  · simp only [Set.indicator_of_notMem hx, le_refl]

section SampleLaw

variable [DecidableEq α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

omit [DecidableEq α] in
theorem iidStream_samples_law (p : PMF α) (n : ℕ) :
    (iidStream p).map (fun ω => samples ω n) = (iidList p n).toMeasure := by
  apply Measure.ext_of_singleton
  intro xs
  rw [Measure.map_apply (measurable_samples_top n) (measurableSet_singleton xs),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton xs), iidList_apply]
  by_cases hlen : xs.length = n
  · rw [if_pos hlen]
    have heq : (fun ω : ℕ → α => samples ω n) ⁻¹' {xs} = prefixEvent xs := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_prefixEvent_iff, hlen]
    rw [heq, iidStream_prefixEvent]
  · rw [if_neg hlen]
    have heq : (fun ω : ℕ → α => samples ω n) ⁻¹' {xs} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have h := congrArg List.length hω
      exact hlen (by simpa using h.symm)
    rw [heq, measure_empty]

end SampleLaw

variable [DecidableEq α] {k : ℕ}

def coalescenceEvent (n : ℕ) (y : α) : Set (ℕ → CollisionBlock α k) :=
  {σ | ∀ x, CollisionMap.backward
    ((samples σ (n + 1)).map CollisionBlock.toCollisionMap) x = y}

def eventualOutputEvent (y : α) : Set (ℕ → CollisionBlock α k) :=
  ⋃ n, coalescenceEvent n y

theorem coalescenceEvent_mono (y : α) :
    Monotone (fun n => coalescenceEvent (k := k) n y) := by
  apply monotone_nat_of_le_succ
  intro n σ hσ x
  rw [samples_succ, List.map_append, CollisionMap.backward_append]
  exact hσ _

theorem eventualOutputEvents_disjoint :
    Pairwise (fun x y : α => Disjoint (eventualOutputEvent (k := k) x)
      (eventualOutputEvent y)) := by
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro σ hx hy
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
  have hn' := coalescenceEvent_mono x (Nat.le_max_left n m) hn
  have hm' := coalescenceEvent_mono y (Nat.le_max_right n m) hm
  exact hxy ((hn' (σ 0).winner).symm.trans (hm' (σ 0).winner))

section Probability

variable [Countable α]

local instance : MeasurableSpace (List (CollisionBlock α k)) := ⊤

theorem measurableSet_coalescenceEvent (n : ℕ) (y : α) :
    MeasurableSet (coalescenceEvent (k := k) n y) := by
  change MeasurableSet ((fun σ : ℕ → CollisionBlock α k => samples σ (n + 1)) ⁻¹'
    {Bs | ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y})
  exact (measurable_samples_top (n + 1)) MeasurableSpace.measurableSet_top

theorem measurableSet_eventualOutputEvent (y : α) :
    MeasurableSet (eventualOutputEvent (k := k) y) :=
  MeasurableSet.iUnion (fun n => measurableSet_coalescenceEvent n y)

theorem backward_constant_mass_le (p : PMF α) (hk : 0 < k) (n : ℕ) (y : α) :
    (iidList (collisionBlockLaw p k hk) n).toMeasure
      {Bs | ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y} ≤
      powered p k hk y := by
  let R := iidList (collisionBlockLaw p k hk) n
  let q := powered p k hk
  let S : Set (List (CollisionBlock α k)) :=
    {Bs | ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y}
  change R.toMeasure S ≤ q y
  calc
    R.toMeasure S = ∑' Bs, S.indicator R Bs :=
      R.toMeasure_apply MeasurableSpace.measurableSet_top
    _ ≤ ∑' Bs, R Bs *
        (q.map (CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap))) y := by
      apply ENNReal.tsum_le_tsum
      intro Bs
      by_cases hBs : Bs ∈ S
      · have hf : CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) =
            Function.const α y := funext hBs
        rw [Set.indicator_of_mem hBs, hf, PMF.map_const, PMF.pure_apply_self, mul_one]
      · rw [Set.indicator_of_notMem hBs]
        exact zero_le _
    _ = q y := congrArg (fun r : PMF α => r y) (backwardSampleLaw_stationary p hk n)

theorem coalescenceEvent_probability_le (p : PMF α) (hk : 0 < k) (n : ℕ) (y : α) :
    iidStream (collisionBlockLaw p k hk) (coalescenceEvent n y) ≤ powered p k hk y := by
  change iidStream (collisionBlockLaw p k hk)
    ((fun σ : ℕ → CollisionBlock α k => samples σ (n + 1)) ⁻¹'
      {Bs | ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y}) ≤ _
  rw [← Measure.map_apply (measurable_samples_top (n + 1))
    MeasurableSpace.measurableSet_top, iidStream_samples_law]
  exact backward_constant_mass_le p hk (n + 1) y

theorem eventualOutputEvent_probability_le (p : PMF α) (hk : 0 < k) (y : α) :
    iidStream (collisionBlockLaw p k hk) (eventualOutputEvent y) ≤ powered p k hk y := by
  rw [eventualOutputEvent, (coalescenceEvent_mono y).measure_iUnion]
  exact iSup_le (fun n => coalescenceEvent_probability_le p hk n y)

theorem eventualOutputEvents_union_one (p : PMF α) (hk : 0 < k) :
    iidStream (collisionBlockLaw p k hk) (⋃ y, eventualOutputEvent y) = 1 := by
  have hm := MeasurableSet.iUnion (fun y : α =>
    measurableSet_eventualOutputEvent (k := k) y)
  apply (mem_ae_iff_prob_eq_one hm).mp
  filter_upwards [iidBlocks_ae_coalescence p hk] with σ hσ
  obtain ⟨n, hn, y, hy⟩ := hσ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply Set.mem_iUnion.mpr
  refine ⟨y, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
  simpa only [coalescenceEvent, Set.mem_setOf_eq, hm] using hy

theorem eventualOutputEvents_mass_one (p : PMF α) (hk : 0 < k) :
    (∑' y, iidStream (collisionBlockLaw p k hk) (eventualOutputEvent y)) = 1 := by
  rw [← measure_iUnion eventualOutputEvents_disjoint
    (fun y => measurableSet_eventualOutputEvent y)]
  exact eventualOutputEvents_union_one p hk

def cftpEventLaw (p : PMF α) (k : ℕ) (hk : 0 < k) : PMF α :=
  ⟨fun y => iidStream (collisionBlockLaw p k hk) (eventualOutputEvent y), by
    rw [← eventualOutputEvents_mass_one p hk]
    exact ENNReal.summable.hasSum⟩

theorem cftpEventLaw_eq_powered (p : PMF α) (hk : 0 < k) :
    cftpEventLaw p k hk = powered p k hk :=
  pmf_eq_of_pointwise_le _ _ (fun y => eventualOutputEvent_probability_le p hk y)

end Probability
end ProbabilityPowering

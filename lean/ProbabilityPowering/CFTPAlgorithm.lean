import ProbabilityPowering.CFTPEvents

set_option autoImplicit false

/-!
# The first empty-dictionary output

The table, stopping rule and output use only the collision blocks. The source
law p and the target law q do not enter these definitions. The first map is
always requested. Infinity is retained for the stopping time; the total output
function uses the first winner only on the nontermination event.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

def cftpTable (σ : ℕ → CollisionBlock α k) (n : ℕ) : ExceptionMap α :=
  (ExceptionMap.ofCollision (σ 0).toCollisionMap).extend
    ((samples (shiftStream σ 1) n).map CollisionBlock.toCollisionMap)

theorem cftpTable_eval (σ : ℕ → CollisionBlock α k) (n : ℕ) (x : α) :
    (cftpTable σ n).eval x = CollisionMap.backward
      ((samples σ (n + 1)).map CollisionBlock.toCollisionMap) x := by
  have hs : samples σ (n + 1) = σ 0 :: samples (shiftStream σ 1) n := by
    rw [Nat.add_comm n 1, samples_add]
    simp [samples, List.ofFn_succ]
  rw [hs, List.map_cons]
  exact ExceptionMap.represents_backward _ _ _

theorem coalescenceEvent_iff_table (σ : ℕ → CollisionBlock α k) (n : ℕ) (y : α) :
    σ ∈ coalescenceEvent n y ↔
      (cftpTable σ n).keys = ∅ ∧ (cftpTable σ n).default = y := by
  change (∀ x, CollisionMap.backward
    ((samples σ (n + 1)).map CollisionBlock.toCollisionMap) x = y) ↔ _
  simp only [← cftpTable_eval]
  constructor
  · intro h
    refine ⟨(cftpTable σ n).keys_empty_iff_constant.mpr ⟨y, h⟩, ?_⟩
    simpa using h (cftpTable σ n).witness
  · rintro ⟨hk, hd⟩ x
    rw [(cftpTable σ n).eval_of_not_mem (by simp [hk]), hd]

def cftpTerminates (σ : ℕ → CollisionBlock α k) : Prop :=
  ∃ n, (cftpTable σ n).keys = ∅

def cftpTime (σ : ℕ → CollisionBlock α k) : WithTop ℕ :=
  if h : cftpTerminates σ then (Nat.find h + 1 : ℕ) else ⊤

def cftpOutput (σ : ℕ → CollisionBlock α k) : α :=
  if h : cftpTerminates σ then (cftpTable σ (Nat.find h)).default else (σ 0).winner

theorem cftpTime_ne_top_iff (σ : ℕ → CollisionBlock α k) :
    cftpTime σ ≠ ⊤ ↔ cftpTerminates σ := by
  unfold cftpTime
  split_ifs with h <;> simp [h]

theorem cftpTime_of_terminates (σ : ℕ → CollisionBlock α k) (h : cftpTerminates σ) :
    cftpTime σ = (Nat.find h + 1 : ℕ) ∧
      (cftpTable σ (Nat.find h)).keys = ∅ ∧
      ∀ m < Nat.find h, (cftpTable σ m).keys ≠ ∅ := by
  exact ⟨by simp [cftpTime, h], Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

theorem cftpTable_empty_mono (σ : ℕ → CollisionBlock α k) {n m : ℕ} (hnm : n ≤ m)
    (hn : (cftpTable σ n).keys = ∅) : (cftpTable σ m).keys = ∅ := by
  have he := (coalescenceEvent_iff_table σ n (cftpTable σ n).default).mpr ⟨hn, rfl⟩
  have hm := coalescenceEvent_mono (cftpTable σ n).default hnm he
  exact ((coalescenceEvent_iff_table σ m _).mp hm).1

theorem cftpTime_pos (σ : ℕ → CollisionBlock α k) : 0 < cftpTime σ := by
  unfold cftpTime
  split_ifs <;> simp

theorem cftpTime_le_succ_iff (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    cftpTime σ ≤ (n + 1 : ℕ) ↔ (cftpTable σ n).keys = ∅ := by
  unfold cftpTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      exact cftpTable_empty_mono σ (by omega) (Nat.find_spec h)
    · intro hn
      have hf := Nat.find_min' h hn
      omega
  · have hn : (cftpTable σ n).keys ≠ ∅ := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem cftpTerminates_iff_event (σ : ℕ → CollisionBlock α k) :
    cftpTerminates σ ↔ ∃ y, σ ∈ eventualOutputEvent y := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(cftpTable σ n).default, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
    exact (coalescenceEvent_iff_table σ n _).mpr ⟨hn, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact ⟨n, ((coalescenceEvent_iff_table σ n y).mp hn).1⟩

theorem cftpOutput_mem_event (σ : ℕ → CollisionBlock α k) (h : cftpTerminates σ) :
    σ ∈ eventualOutputEvent (cftpOutput σ) := by
  apply Set.mem_iUnion.mpr
  refine ⟨Nat.find h, (coalescenceEvent_iff_table σ (Nat.find h) _).mpr ?_⟩
  exact ⟨Nat.find_spec h, by simp [cftpOutput, h]⟩

theorem cftpOutput_eq_of_event (σ : ℕ → CollisionBlock α k) (y : α)
    (h : σ ∈ eventualOutputEvent y) : cftpOutput σ = y := by
  have ht := (cftpTerminates_iff_event σ).mpr ⟨y, h⟩
  have ho := cftpOutput_mem_event σ ht
  by_contra hne
  exact Set.disjoint_left.mp (eventualOutputEvents_disjoint hne) ho h

theorem cftpOutput_eq_iff_event (σ : ℕ → CollisionBlock α k) (h : cftpTerminates σ)
    (y : α) : cftpOutput σ = y ↔ σ ∈ eventualOutputEvent y := by
  constructor
  · intro hy
    simpa only [hy] using cftpOutput_mem_event σ h
  · exact cftpOutput_eq_of_event σ y

theorem cftpOutput_preimage_singleton (y : α) :
    cftpOutput ⁻¹' {y} = eventualOutputEvent (k := k) y ∪
      ((⋃ z, eventualOutputEvent z)ᶜ ∩ {σ | (σ 0).winner = y}) := by
  ext σ
  by_cases ht : cftpTerminates σ
  · have he := (cftpTerminates_iff_event σ).mp ht
    have hmem : σ ∈ ⋃ z, eventualOutputEvent z := Set.mem_iUnion.mpr he
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_inter_iff, Set.mem_compl_iff, hmem, not_true_eq_false,
      false_and, or_false, cftpOutput_eq_iff_event σ ht]
  · have hnone : ¬ ∃ z, σ ∈ eventualOutputEvent z :=
      fun h => ht ((cftpTerminates_iff_event σ).mpr h)
    have hall : ∀ z, σ ∉ eventualOutputEvent z := fun z hz => hnone ⟨z, hz⟩
    simp [cftpOutput, ht, hall]

section Probability

variable [Countable α]

theorem cftpTime_isStoppingTime :
    IsStoppingTime (sampleFiltration (α := CollisionBlock α k)) cftpTime := by
  intro n
  cases n with
  | zero =>
    have heq : {σ : ℕ → CollisionBlock α k | cftpTime σ ≤ 0} = ∅ := by
      ext σ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (cftpTime_pos σ)
    change MeasurableSet[(sampleFiltration (α := CollisionBlock α k)) 0]
      {σ | cftpTime σ ≤ 0}
    rw [heq]
    exact @MeasurableSet.empty (ℕ → CollisionBlock α k)
      ((sampleFiltration (α := CollisionBlock α k)) 0)
  | succ n =>
    let S : Set (List (CollisionBlock α k)) :=
      {Bs | ∃ y, ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y}
    have heq : {σ : ℕ → CollisionBlock α k | cftpTime σ ≤ (n + 1 : ℕ)} =
        (fun σ => samples σ (n + 1)) ⁻¹' S := by
      ext σ
      rw [Set.mem_setOf_eq, cftpTime_le_succ_iff]
      constructor
      · intro hn
        exact ⟨(cftpTable σ n).default,
          (coalescenceEvent_iff_table σ n _).mpr ⟨hn, rfl⟩⟩
      · rintro ⟨y, hy⟩
        exact ((coalescenceEvent_iff_table σ n y).mp hy).1
    change MeasurableSet[MeasurableSpace.comap
      (fun σ : ℕ → CollisionBlock α k => samples σ (n + 1)) ⊤]
      {σ | cftpTime σ ≤ (n + 1 : ℕ)}
    rw [heq]
    exact ⟨S, trivial, rfl⟩

theorem iidBlocks_ae_cftpTerminates (p : PMF α) (hk : 0 < k) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk), cftpTerminates σ := by
  have hm := MeasurableSet.iUnion (fun y : α =>
    measurableSet_eventualOutputEvent (k := k) y)
  have hae := (mem_ae_iff_prob_eq_one hm).mpr (eventualOutputEvents_union_one p hk)
  filter_upwards [hae] with σ hσ
  exact (cftpTerminates_iff_event σ).mpr (Set.mem_iUnion.mp hσ)

theorem iidBlocks_ae_cftpTime_finite (p : PMF α) (hk : 0 < k) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk), cftpTime σ ≠ ⊤ := by
  filter_upwards [iidBlocks_ae_cftpTerminates p hk] with σ hσ
  exact (cftpTime_ne_top_iff σ).mpr hσ

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurable_cftpOutput : Measurable (cftpOutput (α := α) (k := k)) := by
  apply measurable_to_countable'
  intro y
  rw [cftpOutput_preimage_singleton]
  apply (measurableSet_eventualOutputEvent y).union
  apply (MeasurableSet.iUnion (fun z : α =>
    measurableSet_eventualOutputEvent (k := k) z)).compl.inter
  exact (measurableSet_singleton y).preimage
    (measurable_from_top.comp (measurable_pi_apply 0))

theorem cftpOutput_law (p : PMF α) (hk : 0 < k) :
    (iidStream (collisionBlockLaw p k hk)).map cftpOutput = (powered p k hk).toMeasure := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply measurable_cftpOutput (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  calc
    iidStream (collisionBlockLaw p k hk) (cftpOutput ⁻¹' {y}) =
        iidStream (collisionBlockLaw p k hk) (eventualOutputEvent y) := by
      apply measure_congr
      filter_upwards [iidBlocks_ae_cftpTerminates p hk] with σ hσ
      exact propext (cftpOutput_eq_iff_event σ hσ y)
    _ = powered p k hk y := congrArg (fun q : PMF α => q y) (cftpEventLaw_eq_powered p hk)

end Probability
end ProbabilityPowering

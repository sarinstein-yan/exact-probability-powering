import ProbabilityPowering.BackwardTail
import ProbabilityPowering.ConditionalCoordinate
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false

/-! # The finite-time coupling and total-variation display

Total variation of probability laws is the supremum, over measurable
events, of the absolute difference of their masses. The two truncated
differences below express that absolute difference in ENNReal.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology

section General
variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

def eventTotalVariation (μ ν : Measure α) : ℝ≥0∞ :=
  ⨆ s : Set α, ⨆ (_ : MeasurableSet s), (μ s - ν s) ⊔ (ν s - μ s)

theorem eventTotalVariation_self (μ : Measure α) : eventTotalVariation μ μ = 0 := by
  simp [eventTotalVariation]

theorem eventTotalVariation_coupling (μ : Measure Ω) (f g : Ω → α)
    (hf : Measurable f) (hg : Measurable g) :
    eventTotalVariation (μ.map f) (μ.map g) ≤ μ {ω | f ω ≠ g ω} := by
  have hbound (f g : Ω → α) (s : Set α) :
      μ (f ⁻¹' s) ≤ μ (g ⁻¹' s) + μ {ω | f ω ≠ g ω} := by
    apply (measure_mono (show f ⁻¹' s ⊆ (g ⁻¹' s) ∪ {ω | f ω ≠ g ω} from ?_)).trans
      (measure_union_le _ _)
    intro ω hω
    by_cases he : f ω = g ω
    · apply Or.inl
      change g ω ∈ s
      change f ω ∈ s at hω
      rwa [← he]
    · exact Or.inr he
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs]
  apply sup_le
  · apply tsub_le_iff_right.mpr
    simpa only [add_comm] using hbound f g s
  · have h := hbound g f s
    have he : {ω | g ω ≠ f ω} = {ω | f ω ≠ g ω} := by
      ext ω
      exact ne_comm
    rw [he] at h
    apply tsub_le_iff_right.mpr
    simpa only [add_comm] using h

theorem conditionalKernelJoint_product [Countable α] [Countable β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (p : PMF α) (q : PMF β) :
    (conditionalKernelJoint p (fun _ => q)).toMeasure = p.toMeasure.prod q.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    conditionalKernelJoint_apply, ← singleton_prod_singleton, Measure.prod_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end General

section Algorithm
variable {α : Type*} [DecidableEq α] {k : ℕ}

def coupledBackward (m : ℕ) (u : (ℕ → CollisionBlock α k) × α) : α :=
  CollisionMap.backward ((samples u.1 m).map CollisionBlock.toCollisionMap) u.2

def coupledOutput (u : (ℕ → CollisionBlock α k) × α) : α := cftpOutput u.1

theorem coupledBackward_eq_output (m : ℕ) (u : (ℕ → CollisionBlock α k) × α)
    (ht : cftpTime u.1 ≤ (m : ℕ)) : coupledBackward m u = coupledOutput u := by
  cases m with
  | zero => exact (not_le.mpr (cftpTime_pos u.1) ht).elim
  | succ m =>
    have he := (coalescenceEvent_iff_table u.1 m (cftpTable u.1 m).default).mpr
      ⟨(cftpTime_le_succ_iff u.1 m).mp ht, rfl⟩
    have ho := cftpOutput_eq_of_event u.1 (cftpTable u.1 m).default
      (Set.mem_iUnion.mpr ⟨m, he⟩)
    exact (he u.2).trans ho.symm

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
local instance couplingListMeasurable : MeasurableSpace (List (CollisionBlock α k)) := ⊤

def stationaryCoupling (p : PMF α) (hk : 0 < k) :
    Measure ((ℕ → CollisionBlock α k) × α) :=
  (iidStream (collisionBlockLaw p k hk)).prod (powered p k hk).toMeasure

theorem measurable_coupledBackward (m : ℕ) : Measurable (coupledBackward (α := α) (k := k) m) := by
  exact (measurable_of_countable (fun u : List (CollisionBlock α k) × α =>
    CollisionMap.backward (u.1.map CollisionBlock.toCollisionMap) u.2)).comp
      (((measurable_samples_top m).comp measurable_fst).prodMk measurable_snd)

theorem measurable_coupledOutput : Measurable (coupledOutput (α := α) (k := k)) :=
  measurable_cftpOutput.comp measurable_fst

theorem coupledOutput_law (p : PMF α) (hk : 0 < k) :
    (stationaryCoupling p hk).map coupledOutput =
      (iidStream (collisionBlockLaw p k hk)).map cftpOutput := by
  change ((iidStream (collisionBlockLaw p k hk)).prod (powered p k hk).toMeasure).map
    (cftpOutput ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_cftpOutput measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

theorem coupledBackward_stationary (p : PMF α) (hk : 0 < k) (m : ℕ) :
    (stationaryCoupling p hk).map (coupledBackward m) = (powered p k hk).toMeasure := by
  let r := iidList (collisionBlockLaw p k hk) m
  let q := powered p k hk
  let J := conditionalKernelJoint r (fun _ => q)
  let f : (ℕ → CollisionBlock α k) × α → List (CollisionBlock α k) × α :=
    Prod.map (fun σ => samples σ m) id
  let g : List (CollisionBlock α k) × α → α :=
    fun u => CollisionMap.backward (u.1.map CollisionBlock.toCollisionMap) u.2
  have hf : Measurable f := (measurable_samples_top m).prodMap measurable_id
  have hg : Measurable g := measurable_of_countable _
  have hj : (stationaryCoupling p hk).map f = J.toMeasure := by
    rw [stationaryCoupling, ← Measure.map_prod_map _ _ (measurable_samples_top m) measurable_id,
      iidStream_samples_law, Measure.map_id, ← conditionalKernelJoint_product]
  have hs : J.map g = q := by
    simp only [J, conditionalKernelJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact backwardSampleLaw_stationary p hk m
  change (stationaryCoupling p hk).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, hj, PMF.toMeasure_map g J hg, hs]

omit [MeasurableSingletonClass α] in
theorem coupled_disagreement_le_tail (p : PMF α) (hk : 0 < k) (m : ℕ) :
    stationaryCoupling p hk {u | coupledBackward m u ≠ coupledOutput u} ≤
      iidStream (collisionBlockLaw p k hk) {σ | (m : ℕ) < cftpTime σ} := by
  calc
    _ ≤ stationaryCoupling p hk ({σ | (m : ℕ) < cftpTime σ} ×ˢ univ) := by
      apply measure_mono
      intro u hu
      refine ⟨?_, trivial⟩
      by_contra h
      exact hu (coupledBackward_eq_output m u (le_of_not_gt h))
    _ = _ := by rw [stationaryCoupling, Measure.prod_prod, measure_univ, mul_one]

theorem cftp_finite_time_tv_bound (p : PMF α) (hk : 0 < k) (m : ℕ) :
    eventTotalVariation ((iidStream (collisionBlockLaw p k hk)).map cftpOutput)
        (powered p k hk).toMeasure ≤
      stationaryCoupling p hk {u | coupledBackward m u ≠ coupledOutput u} ∧
    stationaryCoupling p hk {u | coupledBackward m u ≠ coupledOutput u} ≤
      iidStream (collisionBlockLaw p k hk) {σ | (m : ℕ) < cftpTime σ} := by
  constructor
  · rw [← coupledOutput_law p hk, ← coupledBackward_stationary p hk m]
    have h := eventTotalVariation_coupling (stationaryCoupling p hk)
      coupledOutput (coupledBackward m) measurable_coupledOutput (measurable_coupledBackward m)
    simpa only [ne_comm] using h
  · exact coupled_disagreement_le_tail p hk m

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem cftp_tail_tendsto_zero (p : PMF α) (hk : 0 < k) :
    Tendsto (fun m : ℕ =>
      iidStream (collisionBlockLaw p k hk) {σ | (m : ℕ) < cftpTime σ}) atTop (𝓝 0) := by
  let μ := iidStream (collisionBlockLaw p k hk)
  let E : ℕ → Set (ℕ → CollisionBlock α k) := fun m => {σ | (m : ℕ) < cftpTime σ}
  have hm : Antitone E := by
    intro i j hij σ hσ
    exact lt_of_le_of_lt (show (i : WithTop ℕ) ≤ j by exact_mod_cast hij) hσ
  have hi : (⋂ m, E m) = {σ | cftpTime σ = ⊤} := by
    ext σ
    simp only [Set.mem_iInter, E, Set.mem_setOf_eq]
    constructor
    · intro h
      by_contra hn
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hn
      have hh := h m
      rw [← hm] at hh
      exact (lt_irrefl (m : WithTop ℕ)) hh
    · intro h m
      simp [h]
  have hz : μ {σ | cftpTime σ = ⊤} = 0 := by
    simpa only [not_not] using (ae_iff.mp (iidBlocks_ae_cftpTime_finite p hk))
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := E)
    (fun m => (measurableSet_cftpTime_tail m).nullMeasurableSet)
    hm ⟨0, measure_ne_top μ _⟩
  rw [hi, hz] at ht
  exact ht

theorem cftp_tv_zero_from_coupling (p : PMF α) (hk : 0 < k) :
    eventTotalVariation ((iidStream (collisionBlockLaw p k hk)).map cftpOutput)
      (powered p k hk).toMeasure = 0 := by
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto' (cftp_tail_tendsto_zero p hk)
  intro m
  exact (cftp_finite_time_tv_bound p hk m).1.trans (cftp_finite_time_tv_bound p hk m).2

end Algorithm
end ProbabilityPowering

import ProbabilityPowering.ConditionalEndpoint

set_option autoImplicit false

/-! # Exact word laws from the retained coordinate

The parser is applied to the entire reconstructed canvas, so arbitrary
aggregation of token sequences and an INVALID output are included.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {H α β : Type*}

theorem historyMarginal_parse (j : PMF (H × α)) (parse : H → α → β) :
    historyMarginal (parseConditionalJoint j parse) = historyMarginal j := by
  simp only [historyMarginal, parseConditionalJoint, PMF.map_comp, Function.comp_def]

theorem conditionalLaw_recovery (j : PMF (H × α)) (R : H → PMF α)
    (hR : ∀ h, historyMarginal j h ≠ 0 → conditionalLabelLaw j h = R h) :
    (historyMarginal j).bind R = outcomeMarginal j := by
  rw [← conditionalLabelLaw_bind j]
  ext a
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro h
  by_cases hh : historyMarginal j h = 0
  · simp [hh]
  · rw [hR h hh]

theorem pure_filter_of_mem (a : α) (A : Set α) (ha : a ∈ A)
    (hA : ∃ b ∈ A, b ∈ (PMF.pure a).support) :
    (PMF.pure a).filter A hA = PMF.pure a := by
  classical
  have hf : A.indicator (PMF.pure a) = (PMF.pure a : α → ℝ≥0∞) := by
    funext b
    by_cases hb : b ∈ A
    · exact Set.indicator_of_mem hb _
    · have hn : b ≠ a := by rintro rfl; exact hb ha
      simp [Set.indicator_of_notMem hb, PMF.pure_apply, hn]
  ext b
  rw [PMF.filter_apply, hf, PMF.tsum_coe]
  simp

theorem pmf_point_of_support (r : PMF α) (a : α)
    (hs : ∀ b ∈ r.support, b = a) : r = PMF.pure a := by
  classical
  have hz (b : α) (hb : b ≠ a) : r b = 0 := by
    by_contra h
    exact hb (hs b ((r.mem_support_iff b).mpr h))
  have ha : r a = 1 := by
    rw [← r.tsum_coe, tsum_eq_single a (fun b hb => hz b hb)]
  ext b
  by_cases hb : b = a
  · subst b
    simp [ha, PMF.pure_apply]
  · simp [hz b hb, PMF.pure_apply, hb]

theorem filter_point_of_support (r : PMF α) (A : Set α) (a : α)
    (hA : ∃ b ∈ A, b ∈ r.support)
    (hs : ∀ b ∈ A, b ∈ r.support → b = a) : r.filter A hA = PMF.pure a := by
  apply pmf_point_of_support
  intro b hb
  obtain ⟨hA', hr⟩ := (PMF.mem_support_filter_iff hA).mp hb
  exact hs b hA' hr

section Canvas
variable {n : ℕ} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

def canvasWordLaw (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (parse : (Fin (n + 1) → α) → β) (h : CanvasHistory n α) : PMF β :=
  (canvasCoordinateLaw rows i mask cleanup select h).map
    (fun a => parse (canvasReconstruct i select h a))

theorem canvasWordJoint_direct (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (parse : (Fin (n + 1) → α) → β) :
    canvasWordJoint rows i mask cleanup select parse =
      parseConditionalJoint (canvasCompletedJoint rows i mask cleanup select)
        (fun h a => parse (canvasReconstruct i select h a)) := by
  simp only [canvasWordJoint, canvasEndpointJoint, parseConditionalJoint,
    PMF.map_comp, Function.comp_def]

theorem canvasWordLaw_exact (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (parse : (Fin (n + 1) → α) → β) (h : CanvasHistory n α)
    (hh : historyMarginal (canvasWordJoint rows i mask cleanup select parse) h ≠ 0) :
    conditionalLabelLaw (canvasWordJoint rows i mask cleanup select parse) h =
      canvasWordLaw rows i mask cleanup select parse h := by
  rw [canvasWordJoint_direct, historyMarginal_parse] at hh
  rw [canvasWordJoint_direct, conditionalLabelLaw_parse _ _ h hh,
    canvasCoordinateLaw_exact _ _ _ _ _ h hh]
  rfl

theorem canvasWordLaw_marginal (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (parse : (Fin (n + 1) → α) → β) :
    (historyMarginal (canvasWordJoint rows i mask cleanup select parse)).bind
      (canvasWordLaw rows i mask cleanup select parse) =
      (canvasSourceLaw rows mask cleanup).map parse := by
  rw [conditionalLaw_recovery _ _ (canvasWordLaw_exact rows i mask cleanup select parse),
    canvasWordJoint_outcome]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem canvasWordLaw_terminal_point (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (parse : (Fin (n + 1) → α) → β) (rest : Fin n → α) (a : α)
    (hr : rows i = PMF.pure a) (ha : a ≠ mask) :
    canvasWordLaw rows i mask cleanup select parse (Sum.inl rest) =
      PMF.pure (parse (i.insertNth a rest)) := by
  have hA : ∃ b ∈ {b | b ≠ mask}, b ∈ (rows i).support := by
    refine ⟨a, ha, ?_⟩
    rw [hr]
    exact (PMF.mem_support_pure_iff a a).mpr rfl
  rw [canvasWordLaw, canvasCoordinateLaw, dif_pos hA]
  have hp : (rows i).filter {b | b ≠ mask} hA = PMF.pure a := by
    simpa only [hr] using pure_filter_of_mem a {b | b ≠ mask} ha
      ⟨a, ha, (PMF.mem_support_pure_iff a a).mpr rfl⟩
  rw [hp, PMF.pure_map]
  rfl

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- A retained coordinate already filled before remasking can only keep its
token or become MASK. Conditioning away from MASK therefore gives a point
mass even when the unconditioned transition row was not a point mass. -/
theorem canvasWordLaw_terminal_remask_point (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (parse : (Fin (n + 1) → α) → β) (rest : Fin n → α) (a : α)
    (hA : ∃ b ∈ {b | b ≠ mask}, b ∈ (rows i).support)
    (hr : ∀ b ∈ (rows i).support, b = mask ∨ b = a) :
    canvasWordLaw rows i mask cleanup select parse (Sum.inl rest) =
      PMF.pure (parse (i.insertNth a rest)) := by
  rw [canvasWordLaw, canvasCoordinateLaw, dif_pos hA]
  have hp : (rows i).filter {b | b ≠ mask} hA = PMF.pure a := by
    apply filter_point_of_support
    intro b hb hs
    exact (hr b hs).resolve_left hb
  rw [hp, PMF.pure_map]
  rfl

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem canvasWordLaw_cleanup_point (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (parse : (Fin (n + 1) → α) → β)
    (raw : (Fin n → α) × α) (rest : Fin n → α) (a : α)
    (hr : cleanup (i.insertNth raw.2 raw.1) (select (i.insertNth raw.2 raw.1)) = PMF.pure a) :
    canvasWordLaw rows i mask cleanup select parse (Sum.inr (raw, rest)) =
      PMF.pure (parse ((select (i.insertNth raw.2 raw.1)).insertNth a rest)) := by
  rw [canvasWordLaw, canvasCoordinateLaw, hr, PMF.pure_map]
  rfl

theorem canvasSourceLaw_no_mask_point (rows : Fin (n + 1) → PMF α) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (x : Fin (n + 1) → α) (hr : ∀ i, rows i = PMF.pure (x i))
    (hx : ∀ i, x i ≠ mask) : canvasSourceLaw rows mask cleanup = PMF.pure x := by
  rw [canvasSourceLaw, finiteIndependentLaw_pure rows x hr, PMF.pure_bind, if_pos hx]

end Canvas
end ProbabilityPowering

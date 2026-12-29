import ProbabilityPowering.ConditionalCanvas
import ProbabilityPowering.ConditionalBranches

set_option autoImplicit false

/-! # The complete final-transition and cleanup experiment

First draw the independent terminal canvas. A mask-free canvas is returned
unchanged; otherwise draw the cleanup canvas conditional on the entire raw
canvas. The history hides one predraw-selected coordinate on each branch.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {α β : Type*} {n : ℕ} [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

abbrev CanvasHistory (n : ℕ) (α : Type*) :=
  (Fin n → α) ⊕ (((Fin n → α) × α) × (Fin n → α))

def canvasCompletedJoint (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) : PMF (CanvasHistory n α × α) :=
  continueHistoryBranch (canvasTerminalJoint rows i mask)
    (fun raw => canvasSplitLaw (cleanup (i.insertNth raw.2 raw.1))
      (select (i.insertNth raw.2 raw.1)))

def canvasReconstruct (i : Fin (n + 1))
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (h : CanvasHistory n α) (a : α) : Fin (n + 1) → α :=
  match h with
  | Sum.inl rest => i.insertNth a rest
  | Sum.inr (raw, rest) => (select (i.insertNth raw.2 raw.1)).insertNth a rest

def canvasSourceLaw (rows : Fin (n + 1) → PMF α) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α) : PMF (Fin (n + 1) → α) :=
  (finiteIndependentLaw rows).bind (fun x =>
    if ∀ j, x j ≠ mask then PMF.pure x else finiteIndependentLaw (cleanup x))

def canvasEndpointJoint (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) :
    PMF (CanvasHistory n α × (Fin (n + 1) → α)) :=
  parseConditionalJoint (canvasCompletedJoint rows i mask cleanup select)
    (canvasReconstruct i select)

theorem canvasSplitLaw_reconstruct (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) :
    (canvasSplitLaw rows i).map (fun x => i.insertNth x.2 x.1) = finiteIndependentLaw rows := by
  rw [canvasSplitLaw, PMF.map_comp]
  simpa only [Function.comp_def, Fin.insertNth_self_removeNth] using
    PMF.map_id (finiteIndependentLaw rows)

theorem canvasEndpointJoint_outcome (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) :
    outcomeMarginal (canvasEndpointJoint rows i mask cleanup select) =
      canvasSourceLaw rows mask cleanup := by
  classical
  simp only [outcomeMarginal, canvasEndpointJoint, parseConditionalJoint,
    canvasCompletedJoint, continueHistoryBranch, PMF.map_comp, PMF.map_bind,
    canvasTerminalJoint, PMF.bind_map, Function.comp_def, canvasSourceLaw]
  congr 1
  funext x
  by_cases hx : ∀ j, x j ≠ mask
  · have hs := (canvas_noMask_split i mask x).mp hx
    simp [coordinateHistory, hs, hx, canvasReconstruct, PMF.map, PMF.pure_bind]
  · have hs : ¬ ((∀ j, i.removeNth x j ≠ mask) ∧ x i ≠ mask) :=
      mt (canvas_noMask_split i mask x).mpr hx
    simp only [coordinateHistory, Set.mem_setOf_eq, hs, if_false, hx,
      PMF.map_comp, Function.comp_def, canvasReconstruct, Fin.insertNth_self_removeNth]
    exact canvasSplitLaw_reconstruct (cleanup x) (select x)

theorem canvasCompletedJoint_terminal (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (rest : Fin n → α)
    (hrest : finiteIndependentLaw (fun j => rows (i.succAbove j)) rest ≠ 0)
    (hgood : ∀ j, rest j ≠ mask)
    (hA : ∃ a ∈ {a | a ≠ mask}, a ∈ (rows i).support) :
    conditionalLabelLaw (canvasCompletedJoint rows i mask cleanup select) (Sum.inl rest) =
      (rows i).filter {a | a ≠ mask} hA := by
  have hh : historyMarginal (canvasTerminalJoint rows i mask) (Sum.inl rest) ≠ 0 := by
    rw [canvasTerminalJoint_eq,
      (coordinateHistory_conditional_true _ _ _ _ rest hrest hgood hA).1]
    exact mul_ne_zero hrest (rowRestrictionMass_ne_zero _ _ hA)
  rw [canvasCompletedJoint, (continueHistoryBranch_conditional_inl _ _ rest hh).2]
  exact canvasTerminal_conditional rows i mask rest hrest hgood hA

theorem canvasCompletedJoint_cleanup (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1))
    (raw : (Fin n → α) × α) (rest : Fin n → α)
    (hraw : historyMarginal (canvasTerminalJoint rows i mask) (Sum.inr raw) ≠ 0)
    (hrest : finiteIndependentLaw
      (fun j => cleanup (i.insertNth raw.2 raw.1)
        ((select (i.insertNth raw.2 raw.1)).succAbove j)) rest ≠ 0) :
    conditionalLabelLaw (canvasCompletedJoint rows i mask cleanup select) (Sum.inr (raw, rest)) =
      cleanup (i.insertNth raw.2 raw.1) (select (i.insertNth raw.2 raw.1)) := by
  have hh : historyMarginal
      (canvasSplitLaw (cleanup (i.insertNth raw.2 raw.1))
        (select (i.insertNth raw.2 raw.1))) rest ≠ 0 := by
    rw [canvasSplitLaw_eq, conditionalKernelJoint_history]
    exact hrest
  rw [canvasCompletedJoint, (continueHistoryBranch_conditional_inr _ _ raw rest hraw hh).2]
  exact canvasCleanup_conditional _ _ rest hrest

/-- The implementable one-coordinate law uses only a transition row or a
cleanup row. The fallback for a zero-probability terminal branch is irrelevant. -/
def canvasCoordinateLaw (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (h : CanvasHistory n α) : PMF α :=
  match h with
  | Sum.inl _ =>
    if hA : ∃ a ∈ {a | a ≠ mask}, a ∈ (rows i).support then
      (rows i).filter {a | a ≠ mask} hA else rows i
  | Sum.inr (raw, _) => cleanup (i.insertNth raw.2 raw.1) (select (i.insertNth raw.2 raw.1))

theorem canvasCoordinateLaw_exact (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (h : CanvasHistory n α)
    (hh : historyMarginal (canvasCompletedJoint rows i mask cleanup select) h ≠ 0) :
    conditionalLabelLaw (canvasCompletedJoint rows i mask cleanup select) h =
      canvasCoordinateLaw rows i mask cleanup select h := by
  obtain ⟨a, ha⟩ := exists_joint_row_ne_zero _ h hh
  rcases h with rest | ⟨raw, rest⟩
  · rw [canvasCompletedJoint, continueHistoryBranch_inl, canvasTerminalJoint_eq,
      coordinateHistoryJoint_inl] at ha
    split_ifs at ha with he
    · have hr : finiteIndependentLaw (fun j => rows (i.succAbove j)) rest ≠ 0 :=
        (mul_ne_zero_iff.mp ha).1
      have hA : ∃ b ∈ {b | b ≠ mask}, b ∈ (rows i).support :=
        ⟨a, he.2, ((rows i).mem_support_iff a).mpr (mul_ne_zero_iff.mp ha).2⟩
      rw [canvasCoordinateLaw, dif_pos hA]
      exact canvasCompletedJoint_terminal rows i mask cleanup select rest hr he.1 hA
    · exact (ha rfl).elim
  · rw [canvasCompletedJoint, continueHistoryBranch_inr, canvasSplitLaw_apply] at ha
    have hr := (mul_ne_zero_iff.mp ha).1
    have hs := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2).1
    exact canvasCompletedJoint_cleanup rows i mask cleanup select raw rest hr hs

def canvasWordJoint (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (parse : (Fin (n + 1) → α) → β) :
    PMF (CanvasHistory n α × β) :=
  parseConditionalJoint (canvasEndpointJoint rows i mask cleanup select) (fun _ => parse)

theorem canvasWordJoint_outcome (rows : Fin (n + 1) → PMF α)
    (i : Fin (n + 1)) (mask : α)
    (cleanup : (Fin (n + 1) → α) → Fin (n + 1) → PMF α)
    (select : (Fin (n + 1) → α) → Fin (n + 1)) (parse : (Fin (n + 1) → α) → β) :
    outcomeMarginal (canvasWordJoint rows i mask cleanup select parse) =
      (canvasSourceLaw rows mask cleanup).map parse := by
  rw [← canvasEndpointJoint_outcome rows i mask cleanup select]
  simp only [outcomeMarginal, canvasWordJoint, parseConditionalJoint,
    PMF.map_comp, Function.comp_def]

end ProbabilityPowering

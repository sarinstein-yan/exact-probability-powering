import ProbabilityPowering.ConditionalCoordinate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-! # Predraw coordinate selection in a finite independent canvas

The retained coordinate may be chosen by any deterministic function of the
predraw context. In particular the earliest eligible coordinate is covered.
The other coordinates are revealed only after the selection is fixed.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {ι α : Type*} [Fintype ι] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

def finiteIndependentLaw (rows : ι → PMF α) : PMF (ι → α) :=
  (Measure.pi (fun i => (rows i).toMeasure)).toPMF

theorem finiteIndependentLaw_apply (rows : ι → PMF α) (x : ι → α) :
    finiteIndependentLaw rows x = ∏ i, rows i (x i) := by
  rw [finiteIndependentLaw, Measure.toPMF_apply, Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem finiteIndependentLaw_pure (rows : ι → PMF α) (x : ι → α)
    (hr : ∀ i, rows i = PMF.pure (x i)) : finiteIndependentLaw rows = PMF.pure x := by
  classical
  apply PMF.ext
  intro y
  rw [finiteIndependentLaw_apply, PMF.pure_apply]
  by_cases hy : y = x
  · subst y
    simp [hr, PMF.pure_apply]
  · rw [if_neg hy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hr, PMF.pure_apply, hi]

variable {n : ℕ}

def canvasSplitLaw (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) :
    PMF ((Fin n → α) × α) :=
  (finiteIndependentLaw rows).map (fun x => (i.removeNth x, x i))

theorem canvasSplitLaw_apply (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1))
    (rest : Fin n → α) (a : α) :
    canvasSplitLaw rows i (rest, a) =
      finiteIndependentLaw (fun j => rows (i.succAbove j)) rest * rows i a := by
  classical
  rw [canvasSplitLaw, PMF.map_apply, tsum_eq_single (i.insertNth a rest)]
  · simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    rw [finiteIndependentLaw_apply, Fin.prod_univ_succAbove _ i,
      Fin.insertNth_apply_same, finiteIndependentLaw_apply]
    simp only [Fin.insertNth_apply_succAbove]
    exact mul_comm _ _
  · intro x hx
    have hne : (rest, a) ≠ (i.removeNth x, x i) := by
      intro he
      apply hx
      calc
        x = i.insertNth (x i) (i.removeNth x) := (i.insertNth_self_removeNth x).symm
        _ = i.insertNth a rest := by
          have hr : rest = i.removeNth x := congrArg Prod.fst he
          have ha : a = x i := congrArg Prod.snd he
          rw [← hr, ← ha]
    simp [hne]

theorem canvasSplitLaw_eq (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) :
    canvasSplitLaw rows i = conditionalKernelJoint
      (finiteIndependentLaw (fun j => rows (i.succAbove j))) (fun _ => rows i) := by
  ext x
  rw [canvasSplitLaw_apply, conditionalKernelJoint_apply]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem canvas_noMask_split (i : Fin (n + 1)) (mask : α) (x : Fin (n + 1) → α) :
    (∀ j, x j ≠ mask) ↔ (∀ j, i.removeNth x j ≠ mask) ∧ x i ≠ mask := by
  rw [i.forall_iff_succAbove]
  exact and_comm

def canvasTerminalJoint (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α) :
    PMF (((Fin n → α) ⊕ ((Fin n → α) × α)) × α) :=
  (finiteIndependentLaw rows).map (fun x =>
    (coordinateHistory (fun rest => ∀ j, rest j ≠ mask) {a | a ≠ mask}
      (i.removeNth x, x i), x i))

theorem canvasTerminalJoint_eq (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1)) (mask : α) :
    canvasTerminalJoint rows i mask = coordinateHistoryJoint
      (finiteIndependentLaw (fun j => rows (i.succAbove j))) (rows i)
      (fun rest => ∀ j, rest j ≠ mask) {a | a ≠ mask} := by
  rw [coordinateHistoryJoint, ← canvasSplitLaw_eq, canvasSplitLaw, PMF.map_comp]
  rfl

theorem canvasTerminal_conditional (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1))
    (mask : α) (rest : Fin n → α)
    (hrest : finiteIndependentLaw (fun j => rows (i.succAbove j)) rest ≠ 0)
    (hgood : ∀ j, rest j ≠ mask) (hA : ∃ a ∈ {a | a ≠ mask}, a ∈ (rows i).support) :
    conditionalLabelLaw (canvasTerminalJoint rows i mask) (Sum.inl rest) =
      (rows i).filter {a | a ≠ mask} hA := by
  rw [canvasTerminalJoint_eq]
  exact (coordinateHistory_conditional_true _ _ _ _ rest hrest hgood hA).2

theorem canvasCleanup_conditional (rows : Fin (n + 1) → PMF α) (i : Fin (n + 1))
    (rest : Fin n → α)
    (hrest : finiteIndependentLaw (fun j => rows (i.succAbove j)) rest ≠ 0) :
    conditionalLabelLaw (canvasSplitLaw rows i) rest = rows i := by
  rw [canvasSplitLaw_eq]
  exact conditionalKernelJoint_conditional _ _ rest hrest

def canvasCleanupContextJoint {C : Type*} (ρ : PMF C)
    (rows : C → Fin (n + 1) → PMF α) (select : C → Fin (n + 1)) :
    PMF ((C × (Fin n → α)) × α) :=
  contextualConditionalJoint ρ (fun c => canvasSplitLaw (rows c) (select c))

theorem canvasCleanupContext_conditional {C : Type*} (ρ : PMF C)
    (rows : C → Fin (n + 1) → PMF α) (select : C → Fin (n + 1))
    (c : C) (rest : Fin n → α) (hc : ρ c ≠ 0)
    (hrest : finiteIndependentLaw (fun j => rows c ((select c).succAbove j)) rest ≠ 0) :
    conditionalLabelLaw (canvasCleanupContextJoint ρ rows select) (c, rest) = rows c (select c) := by
  have hh : historyMarginal (canvasSplitLaw (rows c) (select c)) rest ≠ 0 := by
    rw [canvasSplitLaw_eq, conditionalKernelJoint_history]
    exact hrest
  rw [canvasCleanupContextJoint, (conditionalLabelLaw_context ρ _ c rest hc hh).2,
    canvasCleanup_conditional _ _ rest hrest]

end ProbabilityPowering

import ProbabilityPowering.ConditionalWord
import ProbabilityPowering.ConditionalPairExecution

set_option autoImplicit false

/-! # End-to-end conditional-history square sampler

All terminal and cleanup rows are those of the underlying source. Selection
is fixed from the predraw context or the fully revealed raw canvas. An
arbitrary full-canvas parser includes the word aggregation and INVALID atom.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {C H α β : Type*}

theorem contextual_history_mass (ρ : PMF C) (j : C → PMF (H × α)) (c : C) (h : H) :
    historyMarginal (contextualConditionalJoint ρ j) (c, h) =
      ρ c * historyMarginal (j c) h := by
  simp only [historyMarginal_apply, contextualConditionalJoint_apply, ENNReal.tsum_mul_left]

theorem contextual_outcome_law (ρ : PMF C) (j : C → PMF (H × α)) :
    outcomeMarginal (contextualConditionalJoint ρ j) = ρ.bind (fun c => outcomeMarginal (j c)) := by
  simp only [outcomeMarginal, contextualConditionalJoint, PMF.map_bind,
    PMF.map_comp, Function.comp_def]

/-- C records the state before the last transition (and any additional
earlier context needed to determine its rows and the parser). -/
structure ConditionalCanvasModel (C α β : Type*) (n : ℕ) where
  contextLaw : PMF C
  terminalRows : C → Fin (n + 1) → PMF α
  terminalSelect : C → Fin (n + 1)
  mask : α
  cleanupRows : C → (Fin (n + 1) → α) → Fin (n + 1) → PMF α
  cleanupSelect : C → (Fin (n + 1) → α) → Fin (n + 1)
  parse : C → (Fin (n + 1) → α) → β

namespace ConditionalCanvasModel
variable {n : ℕ} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
variable (M : ConditionalCanvasModel C α β n)

def localJoint (c : C) : PMF (CanvasHistory n α × β) :=
  canvasWordJoint (M.terminalRows c) (M.terminalSelect c) M.mask
    (M.cleanupRows c) (M.cleanupSelect c) (M.parse c)

def joint : PMF ((C × CanvasHistory n α) × β) :=
  contextualConditionalJoint M.contextLaw M.localJoint

def historyLaw : PMF (C × CanvasHistory n α) := historyMarginal M.joint

/-- This row is computed from one retained token row and the full parser,
without evaluating an intractable conditional probability over trajectories. -/
def wordLaw (h : C × CanvasHistory n α) : PMF β :=
  canvasWordLaw (M.terminalRows h.1) (M.terminalSelect h.1) M.mask
    (M.cleanupRows h.1) (M.cleanupSelect h.1) (M.parse h.1) h.2

/-- The original word source, including identity cleanup on mask-free
terminal canvases, at the natural distribution of all predraw contexts. -/
def sourceLaw : PMF β :=
  M.contextLaw.bind (fun c =>
    (canvasSourceLaw (M.terminalRows c) M.mask (M.cleanupRows c)).map (M.parse c))

theorem joint_outcome : outcomeMarginal M.joint = M.sourceLaw := by
  rw [joint, contextual_outcome_law]
  simp only [localJoint, canvasWordJoint_outcome, sourceLaw]

theorem wordLaw_exact (h : C × CanvasHistory n α) (hh : M.historyLaw h ≠ 0) :
    conditionalLabelLaw M.joint h = M.wordLaw h := by
  rcases h with ⟨c, h⟩
  change historyMarginal (contextualConditionalJoint M.contextLaw M.localJoint) (c, h) ≠ 0 at hh
  rw [contextual_history_mass] at hh
  have hc := (mul_ne_zero_iff.mp hh).1
  have hs := (mul_ne_zero_iff.mp hh).2
  rw [joint, (conditionalLabelLaw_context M.contextLaw M.localJoint c h hc hs).2]
  exact canvasWordLaw_exact _ _ _ _ _ _ h hs

theorem wordLaw_marginal : M.historyLaw.bind M.wordLaw = M.sourceLaw := by
  rw [historyLaw, conditionalLaw_recovery _ _ (M.wordLaw_exact), M.joint_outcome]

theorem wordLaw_expectation (y : β) :
    (∑' h, M.historyLaw h * M.wordLaw h y) = M.sourceLaw y := by
  rw [← PMF.bind_apply, M.wordLaw_marginal]

theorem independent_overlap_expectation (y : β) :
    (∑' h₁, ∑' h₂, M.historyLaw h₁ * M.historyLaw h₂ *
      (M.wordLaw h₁ y * M.wordLaw h₂ y)) = (M.sourceLaw y) ^ 2 := by
  rw [independent_history_overlap_marginal, M.wordLaw_marginal]

section Execution
variable [Countable C] [Countable β] [DecidableEq β]

local instance modelTrialMeasurable :
    MeasurableSpace ((C × CanvasHistory n α) × (C × CanvasHistory n α) × Option β) := ⊤

def trial : PMF ((C × CanvasHistory n α) × (C × CanvasHistory n α) × Option β) :=
  historyPairExecutionTrial M.historyLaw M.wordLaw

omit [Countable C] in
theorem trial_accept_return (y : β) :
    (M.trial.map (fun t => t.2.2)) (some y) = (M.sourceLaw y) ^ 2 := by
  rw [trial, historyPairExecutionTrial_verdict, historyPairTrial_some, M.wordLaw_marginal]

theorem trial_acceptance :
    M.trial.toMeasure {t | t.2.2 ∈ historyPairAccept} = powerSum M.sourceLaw 2 := by
  rw [trial, historyPairExecutionTrial_acceptance, M.wordLaw_marginal]

theorem sampler_ae_terminates :
    ∀ᵐ σ ∂iidStream M.trial, historyPairExecutionTime σ ≠ ⊤ :=
  historyPairExecution_ae_finite M.historyLaw M.wordLaw

theorem sampler_output_law [MeasurableSpace β] [MeasurableSingletonClass β] (default : β) :
    (iidStream M.trial).map (historyPairExecutionOutput default) =
      (powered M.sourceLaw 2 (by decide)).toMeasure := by
  rw [trial, historyPairExecutionOutput_law, M.wordLaw_marginal]

theorem sampler_mean_calls :
    (∫⁻ σ, historyPairExecutionCalls σ ∂iidStream M.trial) = 2 / powerSum M.sourceLaw 2 := by
  rw [trial, historyPairExecutionCalls_mean, M.wordLaw_marginal]

theorem sampler_calls_integrable :
    Integrable (fun σ => (historyPairExecutionCalls σ).toReal) (iidStream M.trial) :=
  historyPairExecutionCalls_integrable M.historyLaw M.wordLaw

theorem sampler_real_mean_calls :
    (∫ σ, (historyPairExecutionCalls σ).toReal ∂iidStream M.trial) =
      2 / realPowerSum M.sourceLaw 2 := by
  rw [trial, historyPairExecutionCalls_real_mean, M.wordLaw_marginal]

end Execution
end ConditionalCanvasModel
end ProbabilityPowering

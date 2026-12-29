import ProbabilityPowering.ConditionalPair

set_option autoImplicit false

/-! # Pair rejection with both input histories retained in every trial

Each trial first generates two independent histories, then uses its exact
overlap acceptance/return rule. The stopped execution charges both reads
in every trial, including all rejected trials.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {H α : Type*}

def historyPairExecutionTrial (ν : PMF H) (R : H → PMF α) : PMF (H × H × Option α) :=
  ν.bind (fun h₁ => ν.bind (fun h₂ =>
    (overlapWeightedTrial (R h₁) (R h₂)).map (fun o => (h₁, h₂, o))))

theorem historyPairExecutionTrial_histories (ν : PMF H) (R : H → PMF α) :
    (historyPairExecutionTrial ν R).map (fun t => (t.1, t.2.1)) =
      ν.bind (fun h₁ => ν.map (fun h₂ => (h₁, h₂))) := by
  simp only [historyPairExecutionTrial, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hc (h₁ h₂ : H) : (overlapWeightedTrial (R h₁) (R h₂)).map (fun _ => (h₁, h₂)) =
      PMF.pure (h₁, h₂) := by
    change (overlapWeightedTrial (R h₁) (R h₂)).map (Function.const _ (h₁, h₂)) = _
    exact PMF.map_const _ _
  simp only [hc]
  rfl

theorem historyPairExecutionTrial_verdict [DecidableEq α] [Countable α]
    (ν : PMF H) (R : H → PMF α) :
    (historyPairExecutionTrial ν R).map (fun t => t.2.2) = historyPairTrial ν R := by
  simp only [historyPairExecutionTrial, PMF.map_bind, PMF.map_comp, Function.comp_def,
    overlapWeightedTrial_eq_conditionalPairTrial, historyPairTrial]
  have hi (q : PMF (Option α)) : q.map (fun x => x) = q := PMF.map_id q
  simp only [hi]

def historyPairVerdicts (σ : ℕ → H × H × Option α) : ℕ → Option α := fun n => (σ n).2.2

def historyPairExecutionTime (σ : ℕ → H × H × Option α) : WithTop ℕ :=
  rejectionTime {t | t.2.2 ∈ historyPairAccept} σ

def historyPairExecutionOutput (default : α) (σ : ℕ → H × H × Option α) : α :=
  historyPairOutput default (historyPairVerdicts σ)

def historyPairExecutionCalls (σ : ℕ → H × H × Option α) : ℝ≥0∞ :=
  stoppedCost (fun _ => 2) historyPairExecutionTime σ

theorem historyPairExecutionTime_eq (σ : ℕ → H × H × Option α) :
    historyPairExecutionTime σ = rejectionTime historyPairAccept (historyPairVerdicts σ) := rfl

theorem historyPairExecutionCalls_eq (σ : ℕ → H × H × Option α) :
    historyPairExecutionCalls σ = 2 * ENat.toENNReal (historyPairExecutionTime σ) := by
  rw [historyPairExecutionCalls, stoppedCost, ENNReal.tsum_mul_left, tsum_requestIndicator]

section Probability

local instance executionOptionMeasurable : MeasurableSpace (Option α) := ⊤
local instance executionTrialMeasurable : MeasurableSpace (H × H × Option α) := ⊤

variable [Countable H] [DecidableEq α] [Countable α]

omit [DecidableEq α] in
theorem measurable_historyPairVerdicts : Measurable (historyPairVerdicts (H := H) (α := α)) := by
  apply measurable_pi_iff.mpr
  intro n
  exact (measurable_of_countable (fun t : H × H × Option α => t.2.2)).comp (measurable_pi_apply n)

theorem historyPairVerdicts_law (ν : PMF H) (R : H → PMF α) :
    (iidStream (historyPairExecutionTrial ν R)).map historyPairVerdicts =
      iidStream (historyPairTrial ν R) := by
  change (Measure.infinitePi (fun _ : ℕ => (historyPairExecutionTrial ν R).toMeasure)).map
      (fun σ n => (σ n).2.2) =
    Measure.infinitePi (fun _ : ℕ => (historyPairTrial ν R).toMeasure)
  rw [Measure.infinitePi_map_pi
    (fun _ : ℕ => (historyPairExecutionTrial ν R).toMeasure)
    (f := fun _ (t : H × H × Option α) => t.2.2)
    (fun _ => measurable_of_countable _)]
  congr 1
  funext n
  rw [PMF.toMeasure_map _ _ (measurable_of_countable _), historyPairExecutionTrial_verdict]

theorem historyPairExecutionTrial_acceptance (ν : PMF H) (R : H → PMF α) :
    (historyPairExecutionTrial ν R).toMeasure {t | t.2.2 ∈ historyPairAccept} =
      powerSum (ν.bind R) 2 := by
  change (historyPairExecutionTrial ν R).toMeasure
    ((fun t => t.2.2) ⁻¹' historyPairAccept) = _
  rw [← Measure.map_apply (measurable_of_countable _) MeasurableSpace.measurableSet_top,
    PMF.toMeasure_map _ _ (measurable_of_countable _), historyPairExecutionTrial_verdict,
    historyPairTrial_acceptance]

omit [DecidableEq α] in
theorem historyPairExecutionTime_isStoppingTime :
    IsStoppingTime (sampleFiltration (α := H × H × Option α)) historyPairExecutionTime :=
  rejectionTime_isStoppingTime _

theorem historyPairExecution_ae_finite (ν : PMF H) (R : H → PMF α) :
    ∀ᵐ σ ∂iidStream (historyPairExecutionTrial ν R), historyPairExecutionTime σ ≠ ⊤ := by
  apply iidStream_ae_rejection_finite
  rw [historyPairExecutionTrial_acceptance]
  exact powerSum_ne_zero _ _

theorem historyPairExecutionOutput_law [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : PMF H) (R : H → PMF α) (default : α) :
    (iidStream (historyPairExecutionTrial ν R)).map (historyPairExecutionOutput default) =
      (powered (ν.bind R) 2 (by decide)).toMeasure := by
  change (iidStream (historyPairExecutionTrial ν R)).map
    (historyPairOutput default ∘ historyPairVerdicts) = _
  rw [← Measure.map_map (measurable_historyPairOutput default) measurable_historyPairVerdicts,
    historyPairVerdicts_law, historyPairOutput_law]

theorem historyPairExecutionCalls_mean (ν : PMF H) (R : H → PMF α) :
    (∫⁻ σ, historyPairExecutionCalls σ ∂iidStream (historyPairExecutionTrial ν R)) =
      2 / powerSum (ν.bind R) 2 := by
  change (∫⁻ σ, stoppedCost (fun _ : H × H × Option α => 2)
    (rejectionTime {t | t.2.2 ∈ historyPairAccept}) σ
    ∂iidStream (historyPairExecutionTrial ν R)) = _
  rw [iidStream_rejection_totalCost, historyPairExecutionTrial_acceptance]
  simp

theorem historyPairExecutionCalls_mean_ne_top (ν : PMF H) (R : H → PMF α) :
    (∫⁻ σ, historyPairExecutionCalls σ ∂iidStream (historyPairExecutionTrial ν R)) ≠ ⊤ := by
  rw [historyPairExecutionCalls_mean, div_eq_mul_inv]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr (powerSum_ne_zero _ _))

omit [DecidableEq α] in
theorem measurable_historyPairExecutionCalls :
    Measurable (historyPairExecutionCalls (H := H) (α := α)) :=
  measurable_stoppedCost _ historyPairExecutionTime_isStoppingTime

theorem historyPairExecutionCalls_integrable (ν : PMF H) (R : H → PMF α) :
    Integrable (fun σ => (historyPairExecutionCalls σ).toReal)
      (iidStream (historyPairExecutionTrial ν R)) :=
  integrable_toReal_of_lintegral_ne_top measurable_historyPairExecutionCalls.aemeasurable
    (historyPairExecutionCalls_mean_ne_top ν R)

theorem historyPairExecutionCalls_real_mean (ν : PMF H) (R : H → PMF α) :
    (∫ σ, (historyPairExecutionCalls σ).toReal ∂iidStream (historyPairExecutionTrial ν R)) =
      2 / realPowerSum (ν.bind R) 2 := by
  rw [integral_toReal measurable_historyPairExecutionCalls.aemeasurable
    (ae_lt_top measurable_historyPairExecutionCalls (historyPairExecutionCalls_mean_ne_top ν R)),
    historyPairExecutionCalls_mean]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, realPowerSum]

end Probability
end ProbabilityPowering

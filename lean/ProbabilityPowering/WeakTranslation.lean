import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

set_option autoImplicit false

/-! # Weak convergence under vanishing deterministic translations -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Topology

def probabilityDirac (c : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac c, by infer_instance⟩

theorem tendsto_probabilityDirac {ι : Type*} {l : Filter ι} {c : ι → ℝ} {a : ℝ}
    (hc : Tendsto c l (𝓝 a)) : Tendsto (fun i => probabilityDirac (c i)) l (𝓝 (probabilityDirac a)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun i => ∫ x, f x ∂Measure.dirac (c i)) l
    (𝓝 (∫ x, f x ∂Measure.dirac a))
  simp only [integral_dirac]
  exact (f.continuous.tendsto a).comp hc

def translatedProbability (μ : ProbabilityMeasure ℝ) (c : ℝ) : ProbabilityMeasure ℝ :=
  μ.map (measurable_id.sub_const c).aemeasurable

theorem translatedProbability_prod_dirac (μ : ProbabilityMeasure ℝ) (c : ℝ) :
    (μ.prod (probabilityDirac c)).map (measurable_fst.sub measurable_snd).aemeasurable =
      translatedProbability μ c := by
  apply Subtype.ext
  change ((μ : Measure ℝ).prod (Measure.dirac c)).map (fun z : ℝ × ℝ => z.1 - z.2) =
    (μ : Measure ℝ).map (fun x => x - c)
  rw [Measure.prod_dirac]
  exact Measure.map_map (measurable_fst.sub measurable_snd)
    (show Measurable (fun x : ℝ => (x, c)) from measurable_id.prodMk measurable_const)

@[simp] theorem translatedProbability_zero (μ : ProbabilityMeasure ℝ) :
    translatedProbability μ 0 = μ := by
  apply Subtype.ext
  change (μ : Measure ℝ).map (fun x => x - 0) = (μ : Measure ℝ)
  simpa only [sub_zero] using (Measure.map_id (μ := (μ : Measure ℝ)))

theorem tendsto_translatedProbability {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {c : ι → ℝ} {a : ℝ} (hμ : Tendsto μ l (𝓝 ν)) (hc : Tendsto c l (𝓝 a)) :
    Tendsto (fun i => translatedProbability (μ i) (c i)) l (𝓝 (translatedProbability ν a)) := by
  have hp : Tendsto (fun i => (μ i).prod (probabilityDirac (c i))) l
      (𝓝 (ν.prod (probabilityDirac a))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (ν, probabilityDirac a)).comp
      (hμ.prodMk_nhds (tendsto_probabilityDirac hc))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (f := fun z : ℝ × ℝ => z.1 - z.2) (by fun_prop)
  simpa only [translatedProbability_prod_dirac] using h

theorem tendsto_translatedProbability_zero {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {c : ι → ℝ} (hμ : Tendsto μ l (𝓝 ν)) (hc : Tendsto c l (𝓝 0)) :
    Tendsto (fun i => translatedProbability (μ i) (c i)) l (𝓝 ν) := by
  simpa only [translatedProbability_zero] using tendsto_translatedProbability hμ hc

end ProbabilityPowering

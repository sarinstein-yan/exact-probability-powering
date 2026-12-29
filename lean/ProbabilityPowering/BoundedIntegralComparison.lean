import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

/-! # Integral comparison using a bounded error off an exceptional set -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A measurable function valued in [0,1] is integrable under a probability law. -/
theorem integrable_of_unit_interval {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    using (hb x).2)

/-- For [0,1]-valued functions, a uniform error outside s costs at most μ(s). -/
theorem integral_difference_le_error_add_probability {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hgb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x, x ∉ s → |f x - g x| ≤ δ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ δ + μ.real s := by
  have hfi := integrable_of_unit_interval (μ := μ) hf hfb
  have hgi := integrable_of_unit_interval (μ := μ) hg hgb
  have hsi : Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hb (x : Ω) : |f x - g x| ≤ δ + s.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact (abs_le.mpr ⟨by linarith [(hfb x).1, (hgb x).2],
        by linarith [(hfb x).2, (hgb x).1]⟩).trans (by linarith : (1 : ℝ) ≤ δ + 1)
    · simpa only [Set.indicator_of_notMem hx, add_zero] using hclose x hx
  calc
    _ = |∫ x, f x - g x ∂μ| := by rw [integral_sub hfi hgi]
    _ ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, δ + s.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      integral_mono (hfi.sub hgi).abs ((integrable_const δ).add hsi) hb
    _ = _ := by
      rw [integral_add (integrable_const δ) hsi, integral_indicator_const (1 : ℝ) hs]
      simp

end ProbabilityPowering

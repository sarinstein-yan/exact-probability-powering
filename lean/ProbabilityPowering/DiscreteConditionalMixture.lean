import ProbabilityPowering.BoundedIntegralComparison
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false

/-! # Exact conditional mixtures over countably many measurable fibers

Null fibers have zero weight and can be ignored only almost surely. No
strict-positivity assumption on every possible conditioning value is made.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical

variable {Ω δ : Type*} [MeasurableSpace Ω] [MeasurableSpace δ]
  [Countable δ] [MeasurableSingletonClass δ]
  (μ : Measure Ω) [IsFiniteMeasure μ]

omit [MeasurableSpace δ] [MeasurableSingletonClass δ] [IsFiniteMeasure μ] in
theorem ae_nonnull_discrete_fiber (F : Ω → δ) :
    ∀ᵐ ω ∂μ, μ (F ⁻¹' {F ω}) ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  change μ (F ⁻¹' {d | μ (F ⁻¹' {d}) = 0}) = 0
  apply (measure_preimage_eq_zero_iff_of_countable (Set.to_countable _)).2
  intro d hd
  exact hd

theorem conditional_fiber_ratio_lintegral (F : Ω → δ) (hF : Measurable F)
    (B : Set Ω) (hB : MeasurableSet B) :
    (∫⁻ ω, μ (F ⁻¹' {F ω} ∩ B) / μ (F ⁻¹' {F ω}) ∂μ) = μ B := by
  rw [← lintegral_map (μ := μ)
    (measurable_of_countable (fun d => μ (F ⁻¹' {d} ∩ B) / μ (F ⁻¹' {d}))) hF,
    lintegral_countable']
  simp only [Measure.map_apply hF (measurableSet_singleton _)]
  have hterm (d : δ) : μ (F ⁻¹' {d} ∩ B) / μ (F ⁻¹' {d}) * μ (F ⁻¹' {d}) =
      μ (F ⁻¹' {d} ∩ B) := by
    by_cases hd : μ (F ⁻¹' {d}) = 0
    · have hz : μ (F ⁻¹' {d} ∩ B) = 0 := measure_mono_null Set.inter_subset_left hd
      simp only [hd, hz, ENNReal.zero_div, mul_zero]
    · exact ENNReal.div_mul_cancel hd (measure_ne_top _ _)
  simp_rw [hterm]
  have hdisj : Pairwise (fun d e : δ => Disjoint (F ⁻¹' {d} ∩ B) (F ⁻¹' {e} ∩ B)) := by
    intro d e hde
    apply Set.disjoint_left.2
    intro ω hωd hωe
    exact hde (hωd.1.symm.trans hωe.1)
  rw [← measure_iUnion hdisj (fun d => (hF (measurableSet_singleton d)).inter hB)]
  congr 1
  ext ω
  simp

theorem conditional_fiber_ratio_integral (F : Ω → δ) (hF : Measurable F)
    (B : Set Ω) (hB : MeasurableSet B) :
    (∫ ω, μ.real (F ⁻¹' {F ω} ∩ B) / μ.real (F ⁻¹' {F ω}) ∂μ) = μ.real B := by
  have hf : Measurable (fun ω => μ (F ⁻¹' {F ω} ∩ B) / μ (F ⁻¹' {F ω})) :=
    (measurable_of_countable (fun d => μ (F ⁻¹' {d} ∩ B) / μ (F ⁻¹' {d}))).comp hF
  have hfinite : ∀ᵐ ω ∂μ, μ (F ⁻¹' {F ω} ∩ B) / μ (F ⁻¹' {F ω}) < ∞ := by
    filter_upwards [ae_nonnull_discrete_fiber μ F] with ω hω
    exact lt_top_iff_ne_top.2 (ENNReal.div_ne_top (measure_ne_top _ _) hω)
  have h := integral_toReal hf.aemeasurable hfinite
  rw [conditional_fiber_ratio_lintegral μ F hF B hB] at h
  simpa only [ENNReal.toReal_div, measureReal_def] using h

end ProbabilityPowering

import ProbabilityPowering.PositiveQuadrantIntegral
import ProbabilityPowering.UniformIntersectionLimit

set_option autoImplicit false

/-! # The Rayleigh intersection integral equals one third -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem lintegral_rayleighLaw (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂(rayleighLaw : Measure ℝ)) =
      ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (rayleighDensity x) * f x := by
  rw [rayleighLaw_eq_densityMeasure, rayleighDensityMeasure,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun x => ENNReal.ofReal (rayleighDensity x)) from
        ENNReal.continuous_ofReal.measurable.comp continuous_rayleighDensity.measurable) hf]
  rfl

theorem lintegral_rayleighPairLaw (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂(rayleighPairLaw : Measure (ℝ × ℝ))) =
      ∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
        ENNReal.ofReal (rayleighDensity x) * ENNReal.ofReal (rayleighDensity y) * f (x, y) := by
  change (∫⁻ z, f z ∂(rayleighLaw : Measure ℝ).prod (rayleighLaw : Measure ℝ)) = _
  rw [lintegral_prod _ hf.aemeasurable, lintegral_rayleighLaw _ hf.lintegral_prod_right']
  apply lintegral_congr
  intro x
  have hm : Measurable (fun y : ℝ => f (x, y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_rayleighLaw _ hm]
  rw [← lintegral_const_mul (ENNReal.ofReal (rayleighDensity x))
    (show Measurable (fun y => ENNReal.ofReal (rayleighDensity y) * f (x, y)) from
      (ENNReal.continuous_ofReal.measurable.comp continuous_rayleighDensity.measurable).mul hm)]
  apply lintegral_congr
  intro y
  rw [mul_assoc]

theorem rayleigh_kernel_density_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (rayleighDensity x) * ENNReal.ofReal (rayleighDensity y) *
      ENNReal.ofReal (intersectionKernel (x, y)) =
      ENNReal.ofReal (x * y) * ENNReal.ofReal (Real.exp (-((x + y) ^ 2 / 2))) := by
  rw [← ENNReal.ofReal_mul (rayleighDensity_nonneg hx),
    ← ENNReal.ofReal_mul (mul_nonneg (rayleighDensity_nonneg hx) (rayleighDensity_nonneg hy)),
    ← ENNReal.ofReal_mul (mul_nonneg hx hy), intersectionKernel_of_nonneg hx hy]
  congr 1
  unfold rayleighDensity
  calc
    _ = x * y * (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) * Real.exp (-(x * y))) := by ring
    _ = x * y * Real.exp (-(x ^ 2 / 2) + -(y ^ 2 / 2) + -(x * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ = _ := by rw [show -(x ^ 2 / 2) + -(y ^ 2 / 2) + -(x * y) = -((x + y) ^ 2 / 2) by ring]

theorem lintegral_gaussian_quadrant :
    (∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
      ENNReal.ofReal (x * y) * ENNReal.ofReal (Real.exp (-((x + y) ^ 2 / 2)))) =
        ENNReal.ofReal (1 / 3 : ℝ) := by
  rw [lintegral_positive_quadrant_sum (fun u : ℝ => ENNReal.ofReal (Real.exp (-(u ^ 2 / 2))))
    (by fun_prop)]
  calc
    _ = ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (1 / 6 : ℝ) *
        ENNReal.ofReal (u ^ 3 * Real.exp (-(u ^ 2 / 2))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hu.le 3) (by norm_num)),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      congr 1
      ring
    _ = ENNReal.ofReal (1 / 6 : ℝ) * 2 := by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussian_cubic]
    _ = _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      congr 1
      norm_num

/-- The value is derived for the existing Rayleigh product measure. -/
theorem rayleighIntersectionIntegral_eq_one_third : rayleighIntersectionIntegral = 1 / 3 := by
  rw [rayleighIntersectionIntegral, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall intersectionKernel_nonneg)
    continuous_intersectionKernel.measurable.aestronglyMeasurable,
    lintegral_rayleighPairLaw _
      (show Measurable (fun z => ENNReal.ofReal (intersectionKernel z)) from
        ENNReal.continuous_ofReal.measurable.comp continuous_intersectionKernel.measurable)]
  have he : (∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
      ENNReal.ofReal (rayleighDensity x) * ENNReal.ofReal (rayleighDensity y) *
        ENNReal.ofReal (intersectionKernel (x, y))) = ENNReal.ofReal (1 / 3 : ℝ) := by
    calc
      _ = ∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
          ENNReal.ofReal (x * y) * ENNReal.ofReal (Real.exp (-((x + y) ^ 2 / 2))) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact rayleigh_kernel_density_identity hx.le hy.le
      _ = _ := lintegral_gaussian_quadrant
  rw [he, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- The actual first seen set and second exemption set are asymptotically disjoint
with probability one third, on the original uniform label oracle. -/
theorem tendsto_uniformDisjointProbability :
    Tendsto uniformDisjointProbability atTop (𝓝 (1 / 3 : ℝ)) := by
  simpa only [rayleighIntersectionIntegral_eq_one_third] using
    tendsto_uniformDisjointProbability_integral

end ProbabilityPowering

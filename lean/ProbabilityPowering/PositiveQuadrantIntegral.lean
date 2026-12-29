import ProbabilityPowering.GaussianCubicIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option autoImplicit false

/-! # Integration of the positive-quadrant kernel along x+y=u -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem integral_triangle_polynomial {u : ℝ} (hu : 0 ≤ u) :
    (∫ x : ℝ in Ioo 0 u, x * (u - x)) = u ^ 3 / 6 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => u * t ^ 2 / 2 - t ^ 3 / 3)
      (x * (u - x)) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul u).div_const 2).sub
      (((hasDerivAt_id x).pow 3).div_const 3) using 1
    simp
    ring
  have hc : Continuous (fun x : ℝ => x * (u - x)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 0 u)
  rw [intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo] at hi
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    mul_zero, zero_div, sub_zero] using hi.trans (by ring)

theorem lintegral_triangle_polynomial {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ x : ℝ in Ioo 0 u, ENNReal.ofReal (x * (u - x))) = ENNReal.ofReal (u ^ 3 / 6) := by
  have hi : IntegrableOn (fun x : ℝ => x * (u - x)) (Ioo 0 u) :=
    ((show Continuous (fun x : ℝ => x * (u - x)) by fun_prop).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_triangle_polynomial hu]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)

/-- Tonelli plus the measure-preserving shear (x,y)->(x,x+y).
No finiteness hypothesis is needed for this nonnegative integral identity. -/
theorem lintegral_positive_quadrant_sum (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal (x * y) * h (x + y)) =
      ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (u ^ 3 / 6) * h u := by
  let S : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2}
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (z.1 * (z.2 - z.1)) * h z.2
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hf : Measurable f := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      (measurable_fst.mul (measurable_snd.sub measurable_fst))).mul (hh.comp measurable_snd)
  have hpre : (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) ⁻¹' S = Ioi 0 ×ˢ Ioi 0 := by
    ext z
    simp only [S, mem_preimage, mem_setOf_eq, mem_prod, mem_Ioi, lt_add_iff_pos_right]
  have hshear := (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).setLIntegral_comp_preimage hS hf
  rw [hpre] at hshear
  have hswap := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (S.indicator f) (hf.indicator hS).aemeasurable
  rw [lintegral_indicator hS] at hswap
  have hinner (u : ℝ) : (∫⁻ x : ℝ, S.indicator f (x, u)) =
      if 0 < u then ENNReal.ofReal (u ^ 3 / 6) * h u else 0 := by
    change (∫⁻ x : ℝ, (Ioo 0 u).indicator
      (fun x => ENNReal.ofReal (x * (u - x)) * h u) x) = _
    rw [lintegral_indicator measurableSet_Ioo,
      lintegral_mul_const (h u) (by fun_prop)]
    by_cases hu : 0 < u
    · rw [if_pos hu, lintegral_triangle_polynomial hu.le]
    · rw [if_neg hu, Ioo_eq_empty_of_le (le_of_not_gt hu)]
      simp
  calc
    _ = ∫⁻ z : ℝ × ℝ in Ioi 0 ×ˢ Ioi 0,
        ENNReal.ofReal (z.1 * z.2) * h (z.1 + z.2)
        ∂(volume : Measure ℝ).prod volume := by
      rw [← Measure.prod_restrict, lintegral_prod _
        ((show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.1 * z.2) * h (z.1 + z.2)) from
          (ENNReal.continuous_ofReal.measurable.comp (measurable_fst.mul measurable_snd)).mul
            (hh.comp (measurable_fst.add measurable_snd))).aemeasurable)]
    _ = ∫⁻ z : ℝ × ℝ in S, f z ∂(volume : Measure ℝ).prod volume := by
      simpa only [f, add_sub_cancel_left] using hshear
    _ = ∫⁻ u : ℝ, ∫⁻ x : ℝ, S.indicator f (x, u) := hswap
    _ = ∫⁻ u : ℝ, (Ioi 0).indicator (fun u => ENNReal.ofReal (u ^ 3 / 6) * h u) u := by
      apply lintegral_congr
      intro u
      simpa only [Set.indicator_apply, mem_Ioi] using hinner u
    _ = _ := lintegral_indicator measurableSet_Ioi _

end ProbabilityPowering

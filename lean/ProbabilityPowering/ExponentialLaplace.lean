import ProbabilityPowering.ExponentialResidual
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false

/-! # Exponential survival, density integration and Laplace transform -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem expMeasure_Ioi_nonneg (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ← ofReal_cdf, cdf_expMeasure_eq hr, if_pos ht]
  have he : 0 ≤ 1 - Real.exp (-(r * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le ht)))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 he]
  congr 1
  ring

theorem expMeasure_Ioi_all (r : ℝ) (hr : 0 < r) (t : ℝ) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * max t 0))) := by
  letI := isProbabilityMeasure_expMeasure hr
  by_cases ht : 0 ≤ t
  · simpa only [max_eq_left ht] using expMeasure_Ioi_nonneg r hr ht
  · have hz : expMeasure r (Ioi 0) = 1 := by
      rw [expMeasure_Ioi_nonneg r hr (le_refl 0)]
      simp
    have h : expMeasure r (Ioi t) = 1 :=
      le_antisymm prob_le_one (hz ▸ measure_mono (Ioi_subset_Ioi (le_of_not_ge ht)))
    simpa only [max_eq_right (le_of_not_ge ht), mul_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one] using h

theorem integral_expMeasure_density (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure r) = ∫ x : ℝ in Ioi 0, r * Real.exp (-(r * x)) * f x := by
  rw [expMeasure_eq_withDensity]
  change (∫ x, f x ∂volume.withDensity (ENNReal.ofReal ∘ exponentialPDFReal r)) = _
  rw [
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r))
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun x : ℝ => (exponentialPDF r x).toReal • f x) =
      (Ici (0 : ℝ)).indicator (fun x => r * Real.exp (-(r * x)) * f x) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), exponentialPDF_of_nonneg hx,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le), smul_eq_mul]
    · rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), exponentialPDF_of_neg (lt_of_not_ge hx)]
      simp
  change (∫ x, (exponentialPDF r x).toReal • f x) = _
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

theorem integral_expMeasure_laplace (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    (∫ x, Real.exp (-(a * x)) ∂expMeasure r) = r / (r + a) := by
  rw [integral_expMeasure_density r hr]
  have he (x : ℝ) : r * Real.exp (-(r * x)) * Real.exp (-(a * x)) =
      r * Real.exp (-((r + a) * x)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have hi := integral_pow_mul_exp 0 (a := r + a) (by linarith)
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
    mul_one] at hi
  rw [hi]
  ring

theorem integral_expMeasure_laplace_integrable (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    Integrable (fun x => Real.exp (-(a * x))) (expMeasure r) := by
  by_contra hi
  have h := integral_undef hi
  rw [integral_expMeasure_laplace r a hr ha] at h
  exact (div_pos hr (by linarith)).ne' h

end ProbabilityPowering

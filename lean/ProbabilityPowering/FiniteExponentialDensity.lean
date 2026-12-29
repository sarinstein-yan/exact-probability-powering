import ProbabilityPowering.FiniteVectorIntegration

set_option autoImplicit false

/-! # Density of the actual finite independent exponential vector -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem lintegral_unitExp_density (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂expMeasure 1) = ∫⁻ x : ℝ in Ici 0, ENNReal.ofReal (Real.exp (-x)) * f x := by
  rw [expMeasure_eq_withDensity]
  have hm : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf, ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro x
  change exponentialPDF 1 x * f x = _
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), exponentialPDF_of_nonneg hx]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), exponentialPDF_of_neg (lt_of_not_ge hx)]
    simp

theorem lintegral_finiteUnitExponential_density (n : ℕ)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂finiteUnitExponentialLaw n) =
      ∫⁻ x in nonnegativeOrthant n, ENNReal.ofReal (Real.exp (-∑ i, x i)) * f x := by
  induction n with
  | zero =>
    have ho : nonnegativeOrthant 0 = univ := by ext x; simp [nonnegativeOrthant]
    rw [finiteUnitExponentialLaw, Measure.pi_of_empty, ho, Measure.restrict_univ,
      Measure.volume_pi_eq_dirac]
    simp
  | succ n ih =>
    have hc : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) :=
      hf.comp (continuous_finCons n).measurable
    have hd : Measurable (fun x : Fin (n + 1) → ℝ =>
        ENNReal.ofReal (Real.exp (-∑ i, x i)) * f x) := by fun_prop
    rw [finiteUnitExponentialLaw, lintegral_fin_cons n (expMeasure 1) f hf,
      lintegral_unitExp_density _ hc.lintegral_prod_right',
      lintegral_nonnegativeOrthant_cons n _ hd]
    apply lintegral_congr
    intro a
    have hu : Measurable (fun u : Fin n → ℝ => f (Fin.cons a u)) :=
      hc.comp (measurable_const.prodMk measurable_id)
    change ENNReal.ofReal (Real.exp (-a)) * (∫⁻ u, f (Fin.cons a u) ∂finiteUnitExponentialLaw n) = _
    have hm : Measurable (fun u : Fin n → ℝ =>
        ENNReal.ofReal (Real.exp (-∑ i, u i)) * f (Fin.cons a u)) :=
      (show Measurable (fun u : Fin n → ℝ => ENNReal.ofReal (Real.exp (-∑ i, u i))) by fun_prop).mul hu
    rw [ih _ hu, ← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro u
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end ProbabilityPowering

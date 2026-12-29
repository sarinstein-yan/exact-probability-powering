import ProbabilityPowering.RadialSimplexIntegration
import ProbabilityPowering.FiniteExponentialDensity

set_option autoImplicit false

/-! # Radial density and normalized uniform simplex measure -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def exponentialRadialDensity (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ n * Real.exp (-r))

theorem measurable_exponentialRadialDensity (n : ℕ) : Measurable (exponentialRadialDensity n) := by
  unfold exponentialRadialDensity
  fun_prop

theorem lintegral_exponentialRadialDensity (n : ℕ) :
    (∫⁻ r : ℝ in Ioi 0, exponentialRadialDensity n r) = ENNReal.ofReal (n.factorial : ℝ) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-r)) (Ioi 0) := by
    by_contra h
    have hz := integral_undef h
    have he := integral_pow_mul_exp n (a := 1) (by norm_num)
    simp only [one_mul, one_div_one, one_pow, one_mul] at he
    rw [he] at hz
    exact (show (0 : ℝ) < n.factorial by positivity).ne' hz
  unfold exponentialRadialDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · have he := integral_pow_mul_exp n (a := 1) (by norm_num)
    simpa using congrArg ENNReal.ofReal he
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le n) (Real.exp_pos _).le

theorem lintegral_finiteUnitExponential_radial (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂finiteUnitExponentialLaw (n + 1)) =
      ∫⁻ r : ℝ in Ioi 0, exponentialRadialDensity n r *
        ∫⁻ u in unitSimplex n, f (r • simplexVector n u) := by
  rw [lintegral_finiteUnitExponential_density (n + 1) f hf,
    lintegral_orthant_radial_simplex n _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hs (u : Fin n → ℝ) : (∑ i, (r • simplexVector n u) i) = r := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, simplexVector_sum, mul_one]
  simp_rw [hs]
  have hm : Measurable (fun u : Fin n → ℝ => f (r • simplexVector n u)) :=
    hf.comp ((continuous_const.smul (continuous_simplexVector n)).measurable)
  rw [lintegral_const_mul _ hm, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n)]
  rfl

theorem unitSimplex_density_mass (n : ℕ) :
    ENNReal.ofReal (n.factorial : ℝ) * volume (unitSimplex n) = 1 := by
  have h := lintegral_finiteUnitExponential_radial n (fun _ => 1) measurable_const
  simp only [lintegral_one, measure_univ, Measure.restrict_apply_univ] at h
  rw [lintegral_mul_const _ (measurable_exponentialRadialDensity n),
    lintegral_exponentialRadialDensity] at h
  exact h.symm

theorem volume_unitSimplex (n : ℕ) :
    volume (unitSimplex n) = (ENNReal.ofReal (n.factorial : ℝ))⁻¹ := by
  apply ENNReal.eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  exact unitSimplex_density_mass n

def uniformSimplexLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal (n.factorial : ℝ) • volume.restrict (unitSimplex n)

instance uniformSimplexLaw_isProbability (n : ℕ) : IsProbabilityMeasure (uniformSimplexLaw n) := by
  constructor
  rw [uniformSimplexLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact unitSimplex_density_mass n

theorem uniformSimplexLaw_mem (n : ℕ) : ∀ᵐ u ∂uniformSimplexLaw n, u ∈ unitSimplex n := by
  rw [uniformSimplexLaw]
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_unitSimplex n)) _

theorem lintegral_uniformSimplexLaw (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ u, f u ∂uniformSimplexLaw n) =
      ENNReal.ofReal (n.factorial : ℝ) * ∫⁻ u in unitSimplex n, f u := by
  rw [uniformSimplexLaw, lintegral_smul_measure, smul_eq_mul]

theorem gamma_nat_density (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    gammaPDF ((n : ℝ) + 1) 1 r =
      (ENNReal.ofReal (n.factorial : ℝ))⁻¹ * exponentialRadialDensity n r := by
  rw [gammaPDF_of_nonneg hr, Real.one_rpow, Real.Gamma_nat_eq_factorial,
    add_sub_cancel_right, Real.rpow_natCast, one_mul]
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (n.factorial : ℝ)),
    one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  rfl

theorem lintegral_gamma_nat_density (n : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f r ∂gammaMeasure ((n : ℝ) + 1) 1) =
      (ENNReal.ofReal (n.factorial : ℝ))⁻¹ *
        ∫⁻ r : ℝ in Ioi 0, exponentialRadialDensity n r * f r := by
  rw [gammaMeasure]
  have hm : Measurable (gammaPDF ((n : ℝ) + 1) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf]
  have he : (fun r => gammaPDF ((n : ℝ) + 1) 1 r * f r) =
      (Ici (0 : ℝ)).indicator (fun r => (ENNReal.ofReal (n.factorial : ℝ))⁻¹ *
        (exponentialRadialDensity n r * f r)) := by
    funext r
    by_cases hr : 0 ≤ r
    · rw [Set.indicator_of_mem (show r ∈ Ici (0 : ℝ) from hr), gamma_nat_density n hr, mul_assoc]
    · rw [Set.indicator_of_notMem (show r ∉ Ici (0 : ℝ) from hr), gammaPDF_of_neg (lt_of_not_ge hr), zero_mul]
  change (∫⁻ r, gammaPDF ((n : ℝ) + 1) 1 r * f r) = _
  rw [he, lintegral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
    lintegral_const_mul _ ((measurable_exponentialRadialDensity n).mul hf)]

end ProbabilityPowering

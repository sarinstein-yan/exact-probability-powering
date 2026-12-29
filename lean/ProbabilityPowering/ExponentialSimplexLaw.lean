import ProbabilityPowering.ExponentialSimplexDensity

set_option autoImplicit false

/-! # Actual Gamma radius, uniform simplex coordinates, and independence -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def exponentialRadius (n : ℕ) (x : Fin (n + 1) → ℝ) : ℝ := ∑ i, x i

def exponentialSimplexCoords (n : ℕ) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => x i.succ / exponentialRadius n x

theorem measurable_exponentialRadius (n : ℕ) : Measurable (exponentialRadius n) := by
  unfold exponentialRadius
  fun_prop

theorem measurable_exponentialSimplexCoords (n : ℕ) : Measurable (exponentialSimplexCoords n) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i.succ).div (measurable_exponentialRadius n)

theorem exponentialRadius_radial (n : ℕ) (r : ℝ) (u : Fin n → ℝ) :
    exponentialRadius n (r • simplexVector n u) = r := by
  simp only [exponentialRadius, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    simplexVector_sum, mul_one]

theorem exponentialSimplexCoords_radial (n : ℕ) (r : ℝ) (hr : r ≠ 0) (u : Fin n → ℝ) :
    exponentialSimplexCoords n (r • simplexVector n u) = u := by
  funext i
  change (r • simplexVector n u) i.succ / exponentialRadius n (r • simplexVector n u) = u i
  rw [exponentialRadius_radial]
  simp [simplexVector, hr]

theorem exponentialRadius_simplex_jointLaw (n : ℕ) :
    (finiteUnitExponentialLaw (n + 1)).map (fun x =>
      (exponentialRadius n x, exponentialSimplexCoords n x)) =
      (gammaMeasure ((n : ℝ) + 1) 1).prod (uniformSimplexLaw n) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (n.factorial : ℝ)
  have hc0 : c ≠ 0 := by dsimp [c]; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm := (measurable_exponentialRadius n).prodMk (measurable_exponentialSimplexCoords n)
  apply Measure.ext_of_lintegral
  intro f hf
  have hfm : Measurable (fun x => f (exponentialRadius n x, exponentialSimplexCoords n x)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_finiteUnitExponential_radial n _ hfm,
    lintegral_prod _ hf.aemeasurable,
    lintegral_gamma_nat_density n _ hf.lintegral_prod_right']
  simp_rw [lintegral_uniformSimplexLaw]
  have hi : Measurable (fun r : ℝ => exponentialRadialDensity n r *
      (c * ∫⁻ u in unitSimplex n, f (r, u))) :=
    (measurable_exponentialRadialDensity n).mul (measurable_const.mul hf.lintegral_prod_right')
  rw [← lintegral_const_mul c⁻¹ hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp_rw [exponentialRadius_radial, exponentialSimplexCoords_radial n r hr.ne']
  rw [show c⁻¹ * (exponentialRadialDensity n r * (c * ∫⁻ u in unitSimplex n, f (r, u))) =
    (c⁻¹ * c) * (exponentialRadialDensity n r * ∫⁻ u in unitSimplex n, f (r, u)) by ac_rfl,
    ENNReal.inv_mul_cancel hc0 hct, one_mul]

theorem exponentialRadius_law (n : ℕ) :
    (finiteUnitExponentialLaw (n + 1)).map (exponentialRadius n) =
      gammaMeasure ((n : ℝ) + 1) 1 := by
  have h := congrArg Measure.fst (exponentialRadius_simplex_jointLaw n)
  rw [Measure.fst_map_prodMk (measurable_exponentialSimplexCoords n), Measure.fst_prod] at h
  exact h

theorem exponentialSimplexCoords_law (n : ℕ) :
    (finiteUnitExponentialLaw (n + 1)).map (exponentialSimplexCoords n) = uniformSimplexLaw n := by
  letI := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1)
  have h := congrArg Measure.snd (exponentialRadius_simplex_jointLaw n)
  rw [Measure.snd_map_prodMk (measurable_exponentialRadius n), Measure.snd_prod] at h
  exact h

theorem exponentialRadius_simplex_indep (n : ℕ) :
    IndepFun (exponentialRadius n) (exponentialSimplexCoords n) (finiteUnitExponentialLaw (n + 1)) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_exponentialRadius n).aemeasurable
    (measurable_exponentialSimplexCoords n).aemeasurable,
    exponentialRadius_law, exponentialSimplexCoords_law]
  exact exponentialRadius_simplex_jointLaw n

theorem exponentialRadius_positive (n : ℕ) :
    ∀ᵐ x ∂finiteUnitExponentialLaw (n + 1), 0 < exponentialRadius n x := by
  filter_upwards [finiteUnitExponentialLaw_positive (n + 1)] with x hx
  exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

theorem normalizedExponentialVector_eq_simplex (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : exponentialRadius n x ≠ 0) :
    (fun i => x i / exponentialRadius n x) = simplexVector n (exponentialSimplexCoords n x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change x 0 / exponentialRadius n x = 1 - ∑ j : Fin n, x j.succ / exponentialRadius n x
    rw [← Finset.sum_div]
    apply (eq_sub_iff_add_eq).mpr
    rw [← add_div]
    have hsum : x 0 + ∑ j : Fin n, x j.succ = exponentialRadius n x := (Fin.sum_univ_succ x).symm
    rw [hsum, div_self hx]
  · rfl

end ProbabilityPowering

import ProbabilityPowering.WeibullProductRepresentation

set_option autoImplicit false

/-! # The minimum of independent unit exponentials

The law is identified from every survival probability. The comparison with
the geometric mean is pointwise on nonnegative vectors, not an independence
assumption on statistics of the vector.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def finiteVectorMinimum (k : ℕ) (hk : 0 < k) (x : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x

theorem continuous_finiteVectorMinimum (k : ℕ) (hk : 0 < k) :
    Continuous (finiteVectorMinimum k hk) :=
  Continuous.finset_inf'_apply _ (fun i _ => continuous_apply i)

theorem finiteVectorMinimum_nonneg {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ finiteVectorMinimum k hk x :=
  Finset.le_inf' _ _ (fun i _ => hx i)

theorem finiteVectorMinimum_le {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (i : Fin k) :
    finiteVectorMinimum k hk x ≤ x i := Finset.inf'_le _ (Finset.mem_univ i)

theorem finiteVectorMinimum_preimage_Ioi (k : ℕ) (hk : 0 < k) (t : ℝ) :
    finiteVectorMinimum k hk ⁻¹' Ioi t = Set.univ.pi (fun _ : Fin k => Ioi t) := by
  ext x
  simp [finiteVectorMinimum, Finset.lt_inf'_iff]

theorem finiteVectorMinimum_Ioi (k : ℕ) (hk : 0 < k) (t : ℝ) :
    ((finiteUnitExponentialLaw k).map (finiteVectorMinimum k hk)) (Ioi t) =
      ENNReal.ofReal (Real.exp (-((k : ℝ) * max t 0))) := by
  rw [Measure.map_apply (continuous_finiteVectorMinimum k hk).measurable measurableSet_Ioi,
    finiteVectorMinimum_preimage_Ioi, finiteUnitExponentialLaw, Measure.pi_pi]
  simp_rw [unitExp_Ioi_all]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow,
    ← Real.exp_nat_mul]
  congr 2
  ring
  positivity

theorem finiteVectorMinimum_pushforward (k : ℕ) (hk : 0 < k) :
    (finiteUnitExponentialLaw k).map (finiteVectorMinimum k hk) = expMeasure (k : ℝ) := by
  letI : IsProbabilityMeasure ((finiteUnitExponentialLaw k).map (finiteVectorMinimum k hk)) :=
    Measure.isProbabilityMeasure_map
    (continuous_finiteVectorMinimum k hk).measurable.aemeasurable
  letI := isProbabilityMeasure_expMeasure (show (0 : ℝ) < k by exact_mod_cast hk)
  have ht (t : ℝ) : ((finiteUnitExponentialLaw k).map (finiteVectorMinimum k hk)) (Ioi t) =
      expMeasure (k : ℝ) (Ioi t) := by
    rw [finiteVectorMinimum_Ioi, expMeasure_Ioi_all _ (by exact_mod_cast hk)]
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, ht]

theorem integral_finiteVectorMinimum_laplace (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 ≤ a) :
    (∫ x, Real.exp (-(a * finiteVectorMinimum k hk x)) ∂finiteUnitExponentialLaw k) =
      (k : ℝ) / ((k : ℝ) + a) := by
  rw [← integral_expMeasure_laplace (k : ℝ) a (by exact_mod_cast hk) ha,
    ← finiteVectorMinimum_pushforward k hk]
  rw [integral_map (continuous_finiteVectorMinimum k hk).measurable.aemeasurable
    (show AEStronglyMeasurable (fun y : ℝ => Real.exp (-(a * y))) _ from by fun_prop)]

theorem finiteVectorMinimum_le_geometricMean {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) : finiteVectorMinimum k hk x ≤ nonnegativeGeometricMean x := by
  have hmin := finiteVectorMinimum_nonneg hk x hx
  have he : (∏ _ : Fin k, (finiteVectorMinimum k hk x) ^ (1 / (k : ℝ))) =
      finiteVectorMinimum k hk x := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simpa only [one_div] using Real.rpow_inv_natCast_pow hmin hk.ne'
  rw [← he, nonnegativeGeometricMean_eq_prod]
  apply Finset.prod_le_prod
  · intro i _
    exact Real.rpow_nonneg hmin _
  · intro i _
    exact Real.rpow_le_rpow hmin ((finiteVectorMinimum_le hk x i).trans (le_max_left _ _))
      (by positivity)

end ProbabilityPowering

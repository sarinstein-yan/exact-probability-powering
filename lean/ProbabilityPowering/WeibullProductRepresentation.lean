import ProbabilityPowering.OracleIntersectionMixedLimit
import ProbabilityPowering.ExponentialLaplace
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

/-! # Exponential-vector representation of the actual coalescence constant -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def finiteUnitExponentialLaw (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => expMeasure 1)

instance finiteUnitExponentialLaw_isProbability (k : ℕ) :
    IsProbabilityMeasure (finiteUnitExponentialLaw k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin k => expMeasure 1)))

theorem finiteUnitExponentialLaw_positive (k : ℕ) :
    ∀ᵐ x ∂finiteUnitExponentialLaw k, ∀ i, 0 < x i := by
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => expMeasure 1) (i := i) unitExp_ae_pos

def nonnegativeGeometricMean {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  (∏ i, max (x i) 0) ^ (1 / (k : ℝ))

theorem nonnegativeGeometricMean_eq_prod {k : ℕ} (x : Fin k → ℝ) :
    nonnegativeGeometricMean x = ∏ i, (max (x i) 0) ^ (1 / (k : ℝ)) :=
  (Real.finset_prod_rpow Finset.univ _ (fun i _ => le_max_right (x i) 0) _).symm

theorem nonnegativeGeometricMean_nonneg {k : ℕ} (x : Fin k → ℝ) :
    0 ≤ nonnegativeGeometricMean x :=
  Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => le_max_right (x i) 0)) _

theorem continuous_nonnegativeGeometricMean (k : ℕ) :
    Continuous (nonnegativeGeometricMean (k := k)) := by
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    right
    positivity

theorem product_powerWeibullTransform (k : ℕ) (hk : 0 < k) (x : Fin k → ℝ) :
    (∏ i, powerWeibullTransform k (x i)) = (k.factorial : ℝ) * nonnegativeGeometricMean x := by
  simp_rw [powerWeibullTransform, Real.mul_rpow (by positivity : (0 : ℝ) ≤ k.factorial)
    (le_max_right _ _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show ((k.factorial : ℝ) ^ (1 / (k : ℝ))) ^ k = (k.factorial : ℝ) by
      simpa only [one_div] using Real.rpow_inv_natCast_pow (x := (k.factorial : ℝ))
        (n := k) (by positivity) hk.ne', ← nonnegativeGeometricMean_eq_prod]

theorem powerWeibullSizeVectorLaw_eq_exponential_map (k : ℕ) :
    (powerWeibullSizeVectorLaw k : Measure (Fin k → ℝ)) =
      (finiteUnitExponentialLaw k).map (fun x i => powerWeibullTransform k (x i)) := by
  change Measure.pi (fun _ : Fin k => (expMeasure 1).map (powerWeibullTransform k)) = _
  exact (Measure.pi_map_pi (fun _ : Fin k => (continuous_powerWeibullTransform k).measurable.aemeasurable)).symm

theorem uniformPowerCoalescenceConstant_exponential (k : ℕ) (hk : 0 < k) :
    uniformPowerCoalescenceConstant k =
      ∫ x, Real.exp (-((k.factorial : ℝ) * nonnegativeGeometricMean x)) ∂finiteUnitExponentialLaw k := by
  have hm : Measurable (fun (x : Fin k → ℝ) i => powerWeibullTransform k (x i)) :=
    (continuous_pi (fun i => (continuous_powerWeibullTransform k).comp
      (continuous_apply i))).measurable
  rw [uniformPowerCoalescenceConstant, powerWeibullSizeVectorLaw_eq_exponential_map,
    integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [product_powerWeibullTransform k hk]

theorem geometricMean_le_arithmeticMean {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) : nonnegativeGeometricMean x ≤ (∑ i, x i) / (k : ℝ) := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin k => 1 / (k : ℝ)) x (fun _ _ => by positivity)
    (by simp [hk.ne']) (fun i _ => hx i)
  simpa only [nonnegativeGeometricMean_eq_prod, max_eq_left (hx _),
    ← Finset.sum_mul, ← Finset.mul_sum, one_div, div_eq_mul_inv, mul_comm, mul_one] using h

end ProbabilityPowering

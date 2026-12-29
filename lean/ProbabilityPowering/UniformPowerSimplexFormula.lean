import ProbabilityPowering.ExponentialSimplexReconstruction
import ProbabilityPowering.GammaNatLaplace
import ProbabilityPowering.UniformPowerConstantBounds

set_option autoImplicit false

/-! # The simplex formula for the actual coalescence constant

The chart places the residual coordinate first. This is only a relabelling
of the coordinates in the manuscript: the integrand uses their product.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem nonnegativeGeometricMean_smul {k : ℕ} (hk : 0 < k) (r : ℝ)
    (hr : 0 ≤ r) (x : Fin k → ℝ) :
    nonnegativeGeometricMean (r • x) = r * nonnegativeGeometricMean x := by
  have hm (i : Fin k) : max ((r • x) i) 0 = r * max (x i) 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_zero] using
      (mul_max_of_nonneg (x i) 0 hr).symm
  rw [nonnegativeGeometricMean_eq_prod]
  simp_rw [hm, Real.mul_rpow hr (le_max_right _ _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show (r ^ (1 / (k : ℝ))) ^ k = r by
      simpa only [one_div] using Real.rpow_inv_natCast_pow (x := r) (n := k) hr hk.ne',
    ← nonnegativeGeometricMean_eq_prod]

def simplexCoalescenceKernel (n : ℕ) (u : Fin n → ℝ) : ℝ :=
  (1 / (1 + ((n + 1).factorial : ℝ) * nonnegativeGeometricMean (simplexVector n u))) ^ (n + 1)

theorem continuous_simplexCoalescenceKernel (n : ℕ) : Continuous (simplexCoalescenceKernel n) := by
  have hd : Continuous (fun u => 1 + ((n + 1).factorial : ℝ) *
      nonnegativeGeometricMean (simplexVector n u)) :=
    continuous_const.add (continuous_const.mul
      ((continuous_nonnegativeGeometricMean (n + 1)).comp (continuous_simplexVector n)))
  exact (continuous_const.div hd (fun u => ne_of_gt (by
    have h := nonnegativeGeometricMean_nonneg (simplexVector n u)
    positivity))).pow (n + 1)

theorem simplexCoalescenceKernel_nonneg (n : ℕ) (u : Fin n → ℝ) :
    0 ≤ simplexCoalescenceKernel n u := by
  have h := nonnegativeGeometricMean_nonneg (simplexVector n u)
  unfold simplexCoalescenceKernel
  positivity

theorem simplexCoalescenceKernel_le_one (n : ℕ) (u : Fin n → ℝ) :
    simplexCoalescenceKernel n u ≤ 1 := by
  have h := nonnegativeGeometricMean_nonneg (simplexVector n u)
  apply pow_le_one₀ (by positivity)
  apply (div_le_one (by positivity)).mpr
  have hp : 0 ≤ ((n + 1).factorial : ℝ) * nonnegativeGeometricMean (simplexVector n u) :=
    mul_nonneg (by positivity) h
  linarith

theorem integrable_simplexCoalescenceKernel (n : ℕ) :
    Integrable (simplexCoalescenceKernel n) (uniformSimplexLaw n) := by
  apply Integrable.of_bound (continuous_simplexCoalescenceKernel n).aestronglyMeasurable 1
  exact Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (simplexCoalescenceKernel_nonneg n u)]
    exact simplexCoalescenceKernel_le_one n u)

theorem lintegral_coalescence_exponential_simplex (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(((n + 1).factorial : ℝ) * nonnegativeGeometricMean x)))
      ∂finiteUnitExponentialLaw (n + 1)) =
    ∫⁻ u, ENNReal.ofReal (simplexCoalescenceKernel n u) ∂uniformSimplexLaw n := by
  letI := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1)
  have hf : Measurable (fun x : Fin (n + 1) → ℝ => ENNReal.ofReal
      (Real.exp (-(((n + 1).factorial : ℝ) * nonnegativeGeometricMean x)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_nonnegativeGeometricMean (n + 1))).neg).measurable
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 • simplexVector n p.2) :=
    (continuous_fst.smul ((continuous_simplexVector n).comp continuous_snd)).measurable
  have hfm : Measurable (fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal
      (Real.exp (-(((n + 1).factorial : ℝ) * nonnegativeGeometricMean (p.1 • simplexVector n p.2))))) :=
    hf.comp hm
  rw [← gamma_simplex_reconstruction_law n, lintegral_map hf hm,
    lintegral_prod_symm _ hfm.aemeasurable]
  apply lintegral_congr
  intro u
  calc
    (∫⁻ r, ENNReal.ofReal (Real.exp (-(((n + 1).factorial : ℝ) *
        nonnegativeGeometricMean (r • simplexVector n u)))) ∂gammaMeasure ((n : ℝ) + 1) 1) =
        ∫⁻ r, ENNReal.ofReal (Real.exp (-((((n + 1).factorial : ℝ) *
          nonnegativeGeometricMean (simplexVector n u)) * r))) ∂gammaMeasure ((n : ℝ) + 1) 1 := by
      apply lintegral_congr_ae
      filter_upwards [gamma_nat_positive n] with r hr
      rw [nonnegativeGeometricMean_smul (by omega) r hr.le]
      congr 2
      ring
    _ = ENNReal.ofReal (simplexCoalescenceKernel n u) :=
      lintegral_gamma_nat_laplace n _
        (mul_nonneg (by positivity) (nonnegativeGeometricMean_nonneg _))

theorem uniformPowerCoalescenceConstant_simplex_expectation (n : ℕ) :
    uniformPowerCoalescenceConstant (n + 1) =
      ∫ u, simplexCoalescenceKernel n u ∂uniformSimplexLaw n := by
  have hi := integrable_finiteExponential_nonnegative_laplace (n + 1)
    (fun x => ((n + 1).factorial : ℝ) * nonnegativeGeometricMean x)
    (continuous_const.mul (continuous_nonnegativeGeometricMean (n + 1)))
    (Eventually.of_forall (fun x => mul_nonneg (by positivity) (nonnegativeGeometricMean_nonneg x)))
  rw [uniformPowerCoalescenceConstant_exponential (n + 1) (by omega)]
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (integral_nonneg (simplexCoalescenceKernel_nonneg n))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
    ofReal_integral_eq_lintegral_ofReal (integrable_simplexCoalescenceKernel n)
      (Eventually.of_forall (simplexCoalescenceKernel_nonneg n))]
  exact lintegral_coalescence_exponential_simplex n

theorem simplexCoalescenceKernel_eq_product (n : ℕ) (u : Fin n → ℝ) (hu : u ∈ unitSimplex n) :
    simplexCoalescenceKernel n u =
      1 / (1 + ((n + 1).factorial : ℝ) *
        (∏ i, simplexVector n u i) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) := by
  simp only [simplexCoalescenceKernel, nonnegativeGeometricMean,
    max_eq_left (simplexVector_nonneg hu _), Nat.cast_add, Nat.cast_one, div_pow, one_pow]

theorem uniformPowerCoalescenceConstant_simplex_integral (n : ℕ) :
    uniformPowerCoalescenceConstant (n + 1) =
      (n.factorial : ℝ) * ∫ u in unitSimplex n,
        1 / (1 + ((n + 1).factorial : ℝ) *
          (∏ i, simplexVector n u i) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) := by
  rw [uniformPowerCoalescenceConstant_simplex_expectation, uniformSimplexLaw,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  apply setIntegral_congr_fun (measurableSet_unitSimplex n)
  intro u hu
  exact simplexCoalescenceKernel_eq_product n u hu

theorem product_simplexVector (n : ℕ) (u : Fin n → ℝ) :
    (∏ i, simplexVector n u i) = (∏ i, u i) * (1 - ∑ i, u i) := by
  simp [simplexVector, Fin.prod_univ_succ, mul_comm]

theorem uniformPowerCoalescenceConstant_simplex_chart (n : ℕ) :
    uniformPowerCoalescenceConstant (n + 1) =
      (n.factorial : ℝ) * ∫ u in unitSimplex n,
        1 / (1 + ((n + 1).factorial : ℝ) *
          ((∏ i, u i) * (1 - ∑ i, u i)) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) := by
  simpa only [product_simplexVector] using uniformPowerCoalescenceConstant_simplex_integral n

theorem uniformPowerCoalescenceConstant_full_simplex (n : ℕ) :
    uniformPowerCoalescenceConstant (n + 1) =
      ∫ u, 1 / (1 + ((n + 1).factorial : ℝ) *
        (∏ i : Fin (n + 1), u i) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1)
          ∂fullUniformSimplexLaw n := by
  have hf : Measurable (fun u : Fin (n + 1) → ℝ =>
      1 / (1 + ((n + 1).factorial : ℝ) *
        (∏ i, u i) ^ (1 / ((n : ℝ) + 1))) ^ (n + 1)) := by
    fun_prop
  rw [fullUniformSimplexLaw,
    integral_map (continuous_simplexVector n).measurable.aemeasurable hf.aestronglyMeasurable,
    uniformPowerCoalescenceConstant_simplex_expectation]
  apply integral_congr_ae
  filter_upwards [uniformSimplexLaw_mem n] with u hu
  exact simplexCoalescenceKernel_eq_product n u hu

end ProbabilityPowering

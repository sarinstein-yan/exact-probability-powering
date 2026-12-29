import ProbabilityPowering.FiniteExponentialMinimum

set_option autoImplicit false

/-! # Bounds on the actual coalescence constant and its vanishing limit -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem integral_finiteExponential_sum_laplace (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ x, Real.exp (-(a * ∑ i, x i)) ∂finiteUnitExponentialLaw k) =
      (1 / (1 + a)) ^ k := by
  have he (x : Fin k → ℝ) : Real.exp (-(a * ∑ i, x i)) =
      ∏ i, Real.exp (-(a * x i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [he]
  rw [finiteUnitExponentialLaw, integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-(a * x))),
    integral_expMeasure_laplace 1 a (by norm_num) ha, Fintype.card_fin]

theorem integrable_finiteExponential_nonnegative_laplace (k : ℕ) (f : (Fin k → ℝ) → ℝ)
    (hf : Continuous f) (hp : ∀ᵐ x ∂finiteUnitExponentialLaw k, 0 ≤ f x) :
    Integrable (fun x => Real.exp (-f x)) (finiteUnitExponentialLaw k) := by
  apply Integrable.of_bound (Real.continuous_exp.comp hf.neg).aestronglyMeasurable 1
  filter_upwards [hp] with x hx
  change ‖Real.exp (-f x)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)

theorem uniformPowerCoalescenceConstant_lower_bound (k : ℕ) (hk : 0 < k) :
    (1 / (1 + ((k - 1).factorial : ℝ))) ^ k ≤ uniformPowerCoalescenceConstant k := by
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk.ne').symm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [uniformPowerCoalescenceConstant_exponential k hk,
    ← integral_finiteExponential_sum_laplace k ((k - 1).factorial : ℝ) (by positivity)]
  apply integral_mono_ae
  · apply integrable_finiteExponential_nonnegative_laplace
    · fun_prop
    · filter_upwards [finiteUnitExponentialLaw_positive k] with x hx
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => (hx i).le))
  · apply integrable_finiteExponential_nonnegative_laplace
    · exact continuous_const.mul (continuous_nonnegativeGeometricMean k)
    · exact Eventually.of_forall (fun x => mul_nonneg (by positivity)
        (nonnegativeGeometricMean_nonneg x))
  · filter_upwards [finiteUnitExponentialLaw_positive k] with x hx
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left
      (geometricMean_le_arithmeticMean hk x (fun i => (hx i).le))
      (show (0 : ℝ) ≤ k.factorial by positivity)
    have he : (k.factorial : ℝ) * ((∑ i, x i) / (k : ℝ)) =
        ((k - 1).factorial : ℝ) * ∑ i, x i := by
      rw [hfac]
      field_simp
    rw [he] at h
    linarith

theorem uniformPowerCoalescenceConstant_upper_bound (k : ℕ) (hk : 0 < k) :
    uniformPowerCoalescenceConstant k ≤ 1 / (1 + ((k - 1).factorial : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk.ne').symm
  have he : (k : ℝ) / ((k : ℝ) + (k.factorial : ℝ)) =
      1 / (1 + ((k - 1).factorial : ℝ)) := by
    rw [hfac]
    field_simp
  rw [uniformPowerCoalescenceConstant_exponential k hk, ← he,
    ← integral_finiteVectorMinimum_laplace k hk (k.factorial : ℝ) (by positivity)]
  apply integral_mono_ae
  · apply integrable_finiteExponential_nonnegative_laplace
    · exact continuous_const.mul (continuous_nonnegativeGeometricMean k)
    · exact Eventually.of_forall (fun x => mul_nonneg (by positivity)
        (nonnegativeGeometricMean_nonneg x))
  · apply integrable_finiteExponential_nonnegative_laplace
    · exact continuous_const.mul (continuous_finiteVectorMinimum k hk)
    · filter_upwards [finiteUnitExponentialLaw_positive k] with x hx
      exact mul_nonneg (by positivity) (finiteVectorMinimum_nonneg hk x (fun i => (hx i).le))
  · filter_upwards [finiteUnitExponentialLaw_positive k] with x hx
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (finiteVectorMinimum_le_geometricMean hk x (fun i => (hx i).le)) (by positivity))

theorem uniformPowerCoalescenceConstant_pos (k : ℕ) (hk : 0 < k) :
    0 < uniformPowerCoalescenceConstant k :=
  lt_of_lt_of_le (by positivity) (uniformPowerCoalescenceConstant_lower_bound k hk)

theorem tendsto_uniformPowerCoalescenceConstant_zero :
    Tendsto uniformPowerCoalescenceConstant atTop (𝓝 0) := by
  have hf : Tendsto (fun k : ℕ => ((k - 1).factorial : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (factorial_tendsto_atTop.comp
      (tendsto_atTop_atTop.mpr (fun b => ⟨b + 1, fun n hn => by omega⟩)))
  have hsum : Tendsto (fun k : ℕ => 1 + ((k - 1).factorial : ℝ)) atTop atTop :=
    Filter.Tendsto.add_atTop tendsto_const_nhds hf
  have hu : Tendsto (fun k : ℕ => 1 / (1 + ((k - 1).factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsum
  apply squeeze_zero' _ _ hu
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (uniformPowerCoalescenceConstant_unit k (by omega)).1
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact uniformPowerCoalescenceConstant_upper_bound k hk

end ProbabilityPowering

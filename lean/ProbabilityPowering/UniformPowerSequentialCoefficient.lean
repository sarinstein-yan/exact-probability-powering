import ProbabilityPowering.UniformPowerConstantBounds
import ProbabilityPowering.UniformPowerRejectionRatio
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

set_option autoImplicit false

/-! # Sequential large-power asymptotics of the fixed-power coefficient

These are limits of the coefficient after the population limit has been
taken at each fixed power. No joint population/power approximation is asserted.
-/

noncomputable section
namespace ProbabilityPowering
open Filter
open scoped Topology Classical

theorem log_factorial_root_normalized (k : ℕ) (hk : 0 < k) :
    Real.log (k.factorial : ℝ) / (k : ℝ) - Real.log (k : ℝ) =
      Real.log (Stirling.stirlingSeq k) / (k : ℝ) +
        (Real.log 2 + Real.log (k : ℝ)) / (2 * (k : ℝ)) - 1 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Stirling.log_stirlingSeq_formula k
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hkR.ne',
    Real.log_div hkR.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
  rw [h]
  field_simp
  ring

theorem tendsto_log_factorial_root_normalized :
    Tendsto (fun k : ℕ => Real.log (k.factorial : ℝ) / (k : ℝ) - Real.log (k : ℝ))
      atTop (𝓝 (-1 : ℝ)) := by
  have hi : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hl : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hs0 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k) / (k : ℝ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hs.mul hi
  have h20 : Tendsto (fun k : ℕ => (Real.log 2 + Real.log (k : ℝ)) / (2 * (k : ℝ)))
      atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := Real.log 2)).mul hi).add hl).div_const (2 : ℝ)
    convert h using 1
    · ext k
      simp only [div_eq_mul_inv]
      ring
    · simp
  have h := (hs0.add h20).sub_const (1 : ℝ)
  simp only [add_zero, zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (log_factorial_root_normalized k hk).symm

theorem factorial_root_normalized_exp (k : ℕ) (hk : 0 < k) :
    (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ) =
      Real.exp (Real.log (k.factorial : ℝ) / (k : ℝ) - Real.log (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.exp_sub, Real.exp_log hkR, Real.rpow_def_of_pos (by positivity)]
  congr 2
  ring

theorem tendsto_factorial_root_normalized :
    Tendsto (fun k : ℕ => (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (k : ℝ))
      atTop (𝓝 (1 / Real.exp 1)) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp tendsto_log_factorial_root_normalized
  rw [Real.exp_neg, ← one_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (factorial_root_normalized_exp k hk).symm

theorem tendsto_powerWeibull_mean_coefficient_normalized :
    Tendsto (fun k : ℕ =>
      ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ))) / (k : ℝ))
      atTop (𝓝 (1 / Real.exp 1)) := by
  have hG : ContinuousAt Real.Gamma (1 : ℝ) :=
    (Real.differentiableAt_Gamma (fun m => by
      have hm : (0 : ℝ) ≤ m := by positivity
      linarith)).continuousAt
  have ha : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h := tendsto_factorial_root_normalized.mul (hG.tendsto.comp ha)
  simpa only [Real.Gamma_one, mul_one, div_mul_eq_mul_div] using h

theorem tendsto_uniformPowerCostCoefficient_normalized :
    Tendsto (fun k : ℕ => uniformPowerCostCoefficient k / (k : ℝ) ^ 2)
      atTop (𝓝 (1 / Real.exp 1)) := by
  have hi : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1 - uniformPowerCoalescenceConstant k) / (k : ℝ))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_uniformPowerCoalescenceConstant_zero).mul hi)
    simp only [sub_zero, mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  have h := ht.mul tendsto_powerWeibull_mean_coefficient_normalized
  simpa only [uniformPowerCostCoefficient, one_mul, div_mul_div_comm, pow_two] using h

theorem uniformPowerCostCoefficient_isEquivalent_quadratic :
    Asymptotics.IsEquivalent atTop uniformPowerCostCoefficient
      (fun k : ℕ => (k : ℝ) ^ 2 / Real.exp 1) := by
  have hc : (1 / Real.exp 1 : ℝ) ≠ 0 := by positivity
  have h := (Asymptotics.isEquivalent_const_iff_tendsto hc).mpr
    tendsto_uniformPowerCostCoefficient_normalized
  have he := h.mul (Asymptotics.IsEquivalent.refl (u := fun k : ℕ => (k : ℝ) ^ 2))
  apply (he.congr_left ?_).congr_right (Eventually.of_forall (fun k => by
    change (1 / Real.exp 1) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 / Real.exp 1
    ring))
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ (by positivity)

end ProbabilityPowering

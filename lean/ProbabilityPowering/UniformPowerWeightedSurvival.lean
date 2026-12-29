import ProbabilityPowering.UniformPowerMean
import ProbabilityPowering.ErlangMoments

set_option autoImplicit false

/-! # Polynomially weighted survival integrals for fixed powers

The common integrable envelope works for every nonnegative integer weight.
These are analytic survival-integral statements. Identifying them with moments
of the original stopped discrete draws requires a separate moment bridge.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem pow_mul_collisionPhi_eq_sum (k r : ℕ) (x : ℝ) :
    x ^ r * collisionPhi k x =
      ∑ j ∈ Finset.range k, x ^ (r + j) * Real.exp (-x) / (j.factorial : ℝ) := by
  rw [collisionPhi_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem integrableOn_pow_mul_collisionPhi (k r : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ r * collisionPhi k x) (Ioi 0) := by
  simp_rw [pow_mul_collisionPhi_eq_sum]
  exact integrable_finset_sum _ (fun j _ =>
    (integrableOn_unitExp_power_kernel (r + j)).div_const (j.factorial : ℝ))

theorem integral_pow_mul_collisionPhi (k r : ℕ) :
    (∫ x : ℝ in Ioi 0, x ^ r * collisionPhi k x) =
      ∑ j ∈ Finset.range k, ((r + j).factorial : ℝ) / (j.factorial : ℝ) := by
  simp_rw [pow_mul_collisionPhi_eq_sum]
  rw [integral_finset_sum _ (fun j _ =>
    (integrableOn_unitExp_power_kernel (r + j)).div_const (j.factorial : ℝ))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_div]
  congr 1
  simpa only [one_mul, one_div_one, one_pow, one_mul] using
    integral_pow_mul_exp (r + j) (a := 1) (by norm_num)

theorem integrableOn_pow_mul_uniformPowerSurvival (n k r : ℕ) (hk : 0 < k) :
    IntegrableOn (fun x : ℝ => x ^ r * uniformPowerSurvival n k x) (Ioi 0) := by
  apply (integrableOn_pow_mul_collisionPhi k r).mono'
    ((continuous_id.pow r).mul (continuous_uniformPowerSurvival n k)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖x ^ r * uniformPowerSurvival n k x‖ ≤ x ^ r * collisionPhi k x
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg hx.le r) (uniformPowerSurvival_nonneg n k hk hx.le))]
  exact mul_le_mul_of_nonneg_left (uniformPowerSurvival_le_phi n k hk hx.le) (pow_nonneg hx.le r)

theorem integral_pow_mul_uniformPowerSurvival_le (n k r : ℕ) (hk : 0 < k) :
    (∫ x : ℝ in Ioi 0, x ^ r * uniformPowerSurvival n k x) ≤
      ∑ j ∈ Finset.range k, ((r + j).factorial : ℝ) / (j.factorial : ℝ) := by
  rw [← integral_pow_mul_collisionPhi]
  apply integral_mono_ae (integrableOn_pow_mul_uniformPowerSurvival n k r hk)
    (integrableOn_pow_mul_collisionPhi k r)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_le_mul_of_nonneg_left (uniformPowerSurvival_le_phi n k hk hx.le) (pow_nonneg hx.le r)

theorem tendsto_integral_pow_mul_uniformPowerSurvival (k r : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ x : ℝ in Ioi 0, x ^ r * uniformPowerSurvival n k x) atTop
      (𝓝 (∫ x : ℝ in Ioi 0, x ^ r * Real.exp (-(x ^ k / (k.factorial : ℝ))))) := by
  apply tendsto_integral_of_dominated_convergence (fun x => x ^ r * collisionPhi k x)
  · intro n
    exact ((continuous_id.pow r).mul (continuous_uniformPowerSurvival n k)).aestronglyMeasurable
  · exact integrableOn_pow_mul_collisionPhi k r
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg hx.le r) (uniformPowerSurvival_nonneg n k hk hx.le))]
    exact mul_le_mul_of_nonneg_left (uniformPowerSurvival_le_phi n k hk hx.le) (pow_nonneg hx.le r)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (tendsto_uniformPowerSurvival k hk hx.le).const_mul (x ^ r)

theorem integral_pow_mul_powerWeibullSurvival (k r : ℕ) (hk : 0 < k) :
    (∫ x : ℝ in Ioi 0, x ^ r * Real.exp (-(x ^ k / (k.factorial : ℝ)))) =
      (k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) * (1 / (k : ℝ)) *
        Real.Gamma (((r : ℝ) + 1) / (k : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by positivity
  have he : (fun x : ℝ => x ^ r * Real.exp (-(x ^ k / (k.factorial : ℝ)))) =
      (fun x : ℝ => x ^ (r : ℝ) * Real.exp (-(1 / (k.factorial : ℝ)) * x ^ (k : ℝ))) := by
    funext x
    simp only [Real.rpow_natCast]
    congr 2
    ring
  have hr : (-1 : ℝ) < r := by have h := Nat.cast_nonneg (α := ℝ) r; linarith
  rw [he, integral_rpow_mul_exp_neg_mul_rpow hk' hr (one_div_pos.mpr hf)]
  have hp : (1 / (k.factorial : ℝ)) ^ (-((r : ℝ) + 1) / (k : ℝ)) =
      (k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hf.le]
    congr 1
    ring
  rw [hp]

theorem tendsto_integral_pow_mul_uniformPowerSurvival_gamma (k r : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ x : ℝ in Ioi 0, x ^ r * uniformPowerSurvival n k x) atTop
      (𝓝 ((k.factorial : ℝ) ^ (((r : ℝ) + 1) / (k : ℝ)) * (1 / (k : ℝ)) *
        Real.Gamma (((r : ℝ) + 1) / (k : ℝ)))) := by
  simpa only [integral_pow_mul_powerWeibullSurvival k r hk] using
    tendsto_integral_pow_mul_uniformPowerSurvival k r hk

end ProbabilityPowering

import ProbabilityPowering.UniformPowerClock

set_option autoImplicit false

/-! # General-power collision mean with its exact limiting coefficient

This mean counts inclusive draws from the original oracle. The Poisson clock
is used only to calculate its survival integral; no clock-only mean replaces it.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

theorem uniformPower_poisson_survival (n k : ℕ) (hk : 0 < k) (t : ℝ≥0) :
    poissonCountsLaw (sourceRates (uniformSource n)) t (poissonNoCollision k) =
      ENNReal.ofReal (uniformPowerSurvival n k ((t : ℝ) / uniformPowerScale n k)) := by
  have hs := uniformPowerScale_pos n k
  have he : uniformPowerScale n k * ((t : ℝ) / uniformPowerScale n k) = t := by field_simp
  have h := uniformPower_clock_survival n k hk (div_nonneg t.coe_nonneg hs.le)
  rw [he] at h
  exact (clockedCollision_survival_poissonCounts (uniformSource n) k t).symm.trans h

theorem uniformPower_mean_integral (n k : ℕ) (hk : 0 < k) :
    meanCollisionTime (uniformSource n) k =
      ∫ t : ℝ in Ioi 0, uniformPowerSurvival n k (t / uniformPowerScale n k) := by
  rw [meanCollisionTime, collisionTime_mean_eq_poisson_integral]
  have he : (∫⁻ t : ℝ in Ioi 0,
      poissonCountsLaw (sourceRates (uniformSource n)) t.toNNReal (poissonNoCollision k)) =
      ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (uniformPowerSurvival n k (t / uniformPowerScale n k)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [uniformPower_poisson_survival n k hk, Real.coe_toNNReal t ht.le]
  rw [he]
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal
      (uniformPowerSurvival n k (t / uniformPowerScale n k))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_uniformPowerSurvival n k).comp (continuous_id.div_const _)).measurable
  rw [← integral_toReal hm.aemeasurable (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ENNReal.toReal_ofReal
    (uniformPowerSurvival_nonneg n k hk (div_nonneg ht.le (uniformPowerScale_pos n k).le))

theorem uniformPower_mean_ratio (n k : ℕ) (hk : 0 < k) :
    meanCollisionTime (uniformSource n) k / uniformPowerScale n k =
      ∫ t : ℝ in Ioi 0, uniformPowerSurvival n k t := by
  have hs := uniformPowerScale_pos n k
  have h := integral_comp_mul_right_Ioi (uniformPowerSurvival n k) 0 (inv_pos.mpr hs)
  simp only [inv_inv, smul_eq_mul, ← div_eq_mul_inv, zero_div] at h
  rw [uniformPower_mean_integral n k hk, h]
  field_simp

theorem tendsto_uniformPower_mean_ratio (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => meanCollisionTime (uniformSource n) k / uniformPowerScale n k)
      atTop (𝓝 ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)))) := by
  have hi : (∫ t : ℝ in Ioi 0, Real.exp (-(t ^ k / (k.factorial : ℝ)))) =
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) := by
    simpa only [one_mul, div_one] using integral_collisionLower k hk (a := 1) (by norm_num)
  simpa only [uniformPower_mean_ratio _ k hk, hi] using tendsto_integral_uniformPowerSurvival k hk

end ProbabilityPowering

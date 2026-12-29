import ProbabilityPowering.UniformPowerSurvival

set_option autoImplicit false

/-! # General-power survival on the original uniform marked oracle -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

theorem uniformPower_clock_survival (n k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    clockedOracleLaw (uniformSource n)
      {z | ENNReal.ofReal (uniformPowerScale n k * t) < clockedCollisionTime k z} =
        ENNReal.ofReal (uniformPowerSurvival n k t) := by
  let u : ℝ≥0 := ⟨uniformPowerScale n k * t, mul_nonneg (uniformPowerScale_pos n k).le ht⟩
  have hp := clockedCollision_survival_product (uniformSource n) k u
  simp_rw [uniformSource_mass] at hp
  rw [tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  change _ = ENNReal.ofReal (collisionPhi k (((n : ℝ) + 1)⁻¹ *
    (uniformPowerScale n k * t))) ^ (n + 1) at hp
  rw [uniformPower_rate_identity] at hp
  rw [← ENNReal.ofReal_pow
    (collisionPhi_pos k hk (div_nonneg ht (uniformPowerRoot_pos n k).le)).le] at hp
  exact hp

theorem uniformPowerSurvival_le_phi (n k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    uniformPowerSurvival n k t ≤ collisionPhi k t := by
  let u : ℝ≥0 := ⟨uniformPowerScale n k * t, mul_nonneg (uniformPowerScale_pos n k).le ht⟩
  have h := (clockedCollision_survival_bounds (uniformSource n) hk u).2
  change clockedOracleLaw (uniformSource n)
      {z | ENNReal.ofReal (uniformPowerScale n k * t) < clockedCollisionTime k z} ≤
    ENNReal.ofReal (collisionPhi k
      (collisionScale (uniformSource n) k * (uniformPowerScale n k * t))) at h
  rw [uniformPower_clock_survival n k hk ht, uniformSource_collision_scale n k hk] at h
  change ENNReal.ofReal (uniformPowerSurvival n k t) ≤
    ENNReal.ofReal (collisionPhi k ((uniformPowerScale n k)⁻¹ *
      (uniformPowerScale n k * t))) at h
  rw [inv_mul_cancel_left₀ (uniformPowerScale_pos n k).ne'] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (uniformPowerSurvival_nonneg n k hk ht),
    ENNReal.toReal_ofReal (collisionPhi_pos k hk ht).le] using hr

theorem tendsto_uniformPower_clock_survival (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => clockedOracleLaw (uniformSource n)
      {z | ENNReal.ofReal (uniformPowerScale n k * t) < clockedCollisionTime k z})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(t ^ k / (k.factorial : ℝ)))))) := by
  simpa only [Function.comp_def, uniformPower_clock_survival _ k hk ht] using
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_uniformPowerSurvival k hk ht)

theorem continuous_uniformPowerSurvival (n k : ℕ) : Continuous (uniformPowerSurvival n k) := by
  have ha : Continuous (fun t : ℝ => t / uniformPowerRoot n k) := continuous_id.div_const _
  exact ((Real.continuous_exp.comp ha.neg).mul ((continuous_expPartial k).comp ha)).pow _

theorem integrableOn_uniformPowerSurvival (n k : ℕ) (hk : 0 < k) :
    IntegrableOn (uniformPowerSurvival n k) (Ioi 0) := by
  have hb : IntegrableOn (collisionPhi k) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_collisionPhi k (a := 1) (by norm_num)
  apply hb.mono' (continuous_uniformPowerSurvival n k).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (uniformPowerSurvival_nonneg n k hk ht.le)]
  exact uniformPowerSurvival_le_phi n k hk ht.le

theorem tendsto_integral_uniformPowerSurvival (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => ∫ t : ℝ in Ioi 0, uniformPowerSurvival n k t) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, Real.exp (-(t ^ k / (k.factorial : ℝ))))) := by
  apply tendsto_integral_of_dominated_convergence (collisionPhi k)
  · intro n
    exact (continuous_uniformPowerSurvival n k).aestronglyMeasurable
  · simpa only [one_mul] using integrableOn_collisionPhi k (a := 1) (by norm_num)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (uniformPowerSurvival_nonneg n k hk ht.le)]
    exact uniformPowerSurvival_le_phi n k hk ht.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tendsto_uniformPowerSurvival k hk ht.le

end ProbabilityPowering

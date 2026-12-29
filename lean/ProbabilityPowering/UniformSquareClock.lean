import ProbabilityPowering.UniformSquareSurvival
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option autoImplicit false

/-! # Rayleigh survival for the original uniform marked-clock collision -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

theorem uniform_sqrt_rate_identity (n : ℕ) (t : ℝ) :
    ((n : ℝ) + 1)⁻¹ * (Real.sqrt ((n : ℝ) + 1) * t) =
      t / Real.sqrt ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs := Real.sqrt_pos.mpr hn
  have he := Real.sq_sqrt hn.le
  field_simp
  rw [he]

/-- Exact survival under the existing clockedOracleLaw, not a new model. -/
theorem uniformSquare_clock_survival (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clockedOracleLaw (uniformSource n)
      {z | ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * t) < clockedCollisionTime 2 z} =
        ENNReal.ofReal (uniformSquareSurvival n t) := by
  let u : ℝ≥0 := ⟨Real.sqrt ((n : ℝ) + 1) * t, mul_nonneg (Real.sqrt_nonneg _) ht⟩
  have hp := clockedCollision_survival_product (uniformSource n) 2 u
  simp_rw [uniformSource_mass] at hp
  rw [tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  change _ = ENNReal.ofReal (collisionPhi 2 (((n : ℝ) + 1)⁻¹ *
    (Real.sqrt ((n : ℝ) + 1) * t))) ^ (n + 1) at hp
  rw [uniform_sqrt_rate_identity] at hp
  rw [← ENNReal.ofReal_pow
    (collisionPhi_pos 2 (by decide) (div_nonneg ht (Real.sqrt_nonneg _))).le] at hp
  exact hp

theorem uniformSquareSurvival_le_phi (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    uniformSquareSurvival n t ≤ collisionPhi 2 t := by
  let u : ℝ≥0 := ⟨Real.sqrt ((n : ℝ) + 1) * t, mul_nonneg (Real.sqrt_nonneg _) ht⟩
  have h := (clockedCollision_survival_bounds (uniformSource n) (k := 2) (by decide) u).2
  change clockedOracleLaw (uniformSource n)
      {z | ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * t) < clockedCollisionTime 2 z} ≤
    ENNReal.ofReal (collisionPhi 2
      (collisionScale (uniformSource n) 2 * (Real.sqrt ((n : ℝ) + 1) * t))) at h
  rw [uniformSquare_clock_survival n ht, uniformSource_square_scale] at h
  have hs : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he : 1 / Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1) * t) = t := by
    field_simp
  rw [he] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (uniformSquareSurvival_nonneg n ht),
    ENNReal.toReal_ofReal (collisionPhi_pos 2 (by decide) ht).le] using hr

/-- The actual clocked first collision has the limiting Rayleigh survival. -/
theorem tendsto_uniformSquare_clock_survival {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => clockedOracleLaw (uniformSource n)
      {z | ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1) * t) < clockedCollisionTime 2 z})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))))) := by
  simpa only [Function.comp_def, uniformSquare_clock_survival _ ht] using
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_uniformSquareSurvival ht)

theorem continuous_uniformSquareSurvival (n : ℕ) : Continuous (uniformSquareSurvival n) := by
  have ha : Continuous (fun t : ℝ => t / Real.sqrt ((n : ℝ) + 1)) :=
    continuous_id.div_const _
  exact ((Real.continuous_exp.comp ha.neg).mul ((continuous_expPartial 2).comp ha)).pow _

theorem integrableOn_uniformSquareSurvival (n : ℕ) :
    IntegrableOn (uniformSquareSurvival n) (Ioi 0) := by
  have hb : IntegrableOn (collisionPhi 2) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_collisionPhi 2 (a := 1) (by norm_num)
  apply hb.mono' (continuous_uniformSquareSurvival n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (uniformSquareSurvival_nonneg n ht.le)]
  exact uniformSquareSurvival_le_phi n ht.le

/-- Dominated convergence of the normalized survival integrals. -/
theorem tendsto_integral_uniformSquareSurvival :
    Tendsto (fun n : ℕ => ∫ t : ℝ in Ioi 0, uniformSquareSurvival n t) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, Real.exp (-(t ^ 2 / 2)))) := by
  apply tendsto_integral_of_dominated_convergence (collisionPhi 2)
  · intro n
    exact (continuous_uniformSquareSurvival n).aestronglyMeasurable
  · simpa only [one_mul] using integrableOn_collisionPhi 2 (a := 1) (by norm_num)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (uniformSquareSurvival_nonneg n ht.le)]
    exact uniformSquareSurvival_le_phi n ht.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tendsto_uniformSquareSurvival ht.le

end ProbabilityPowering

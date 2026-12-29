import ProbabilityPowering.CollisionExpectation
import ProbabilityPowering.PoissonNormalized
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-! # Uniform square collision survival on the original marked oracle

Index n denotes n+1 labels, so every source is nonempty. The normalized
Poissonized survival tends to the Rayleigh survival exp(-t^2/2).
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

/-- A uniform source on n+1 labels; no zero-size source is introduced. -/
def uniformSource (n : ℕ) : PMF (Fin (n + 1)) := PMF.uniformOfFintype _

theorem uniformSource_mass (n : ℕ) (a : Fin (n + 1)) :
    mass (uniformSource n) a = ((n : ℝ) + 1)⁻¹ := by
  simp only [mass, uniformSource, PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [Nat.cast_add, Nat.cast_one]

theorem uniformSource_square_sum (n : ℕ) :
    realPowerSum (uniformSource n) 2 = ((n : ℝ) + 1)⁻¹ := by
  rw [realPowerSum_eq_tsum, tsum_fintype]
  simp only [uniformSource_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem uniformSource_square_scale (n : ℕ) :
    collisionScale (uniformSource n) 2 = 1 / Real.sqrt ((n : ℝ) + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hroot := Real.sqrt_pos.mpr hpos
  have hsq : (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
    rw [div_pow, Real.sq_sqrt hpos.le]
    simp
  have hs := collisionScale_pow (uniformSource n) (k := 2) (by decide)
  rw [uniformSource_square_sum] at hs
  have hc := collisionScale_pos (uniformSource n) (k := 2) (by decide)
  have hi : 0 < 1 / Real.sqrt ((n : ℝ) + 1) := one_div_pos.mpr hroot
  nlinarith

/-- Survival at time sqrt(n+1)*t under the original uniform source. -/
def uniformSquareSurvival (n : ℕ) (t : ℝ) : ℝ :=
  collisionPhi 2 (t / Real.sqrt ((n : ℝ) + 1)) ^ (n + 1)

theorem uniformSquareSurvival_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ uniformSquareSurvival n t :=
  pow_nonneg (collisionPhi_pos 2 (by decide) (div_nonneg ht (Real.sqrt_nonneg _))).le _

theorem uniformSquareSurvival_exp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    uniformSquareSurvival n t =
      Real.exp (-(t ^ 2 * normalizedCollisionLog 2 (t / Real.sqrt ((n : ℝ) + 1)))) := by
  by_cases ht0 : t = 0
  · subst t
    simp [uniformSquareSurvival, collisionPhi, expPartial_at_zero]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs := Real.sqrt_pos.mpr hn
  rw [uniformSquareSurvival, collisionPhi_eq_exp_neg_log 2 (by decide)
    (div_nonneg ht hs.le), ← Real.exp_nat_mul,
    normalizedCollisionLog_eq_div_pow 2 (by decide) (div_pos htpos hs)]
  congr 1
  rw [div_pow, Real.sq_sqrt hn.le, Nat.cast_add, Nat.cast_one]
  field_simp

theorem tendsto_uniformSquare_argument (t : ℝ) :
    Tendsto (fun n : ℕ => t / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  exact (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop t

/-- The normalized survival limit, including t=0. -/
theorem tendsto_uniformSquareSurvival {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => uniformSquareSurvival n t) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
  have hz : Tendsto (fun n : ℕ => t / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_uniformSquare_argument t,
      Eventually.of_forall (fun n => div_nonneg ht (Real.sqrt_nonneg _))⟩
  have hc := (continuousOn_normalizedCollisionLog 2 (by decide) 0 (by simp)).tendsto.comp hz
  have hc' : Tendsto (fun n : ℕ => normalizedCollisionLog 2
      (t / Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 ((1 : ℝ) / 2)) := by
    simpa only [normalizedCollisionLog_at_zero 2 (by decide), Nat.factorial, Nat.cast_ofNat]
      using hc
  have he := (Real.continuous_exp.tendsto _).comp (hc'.const_mul (t ^ 2)).neg
  simpa only [Function.comp_def, ← uniformSquareSurvival_exp _ ht, mul_one_div] using he

end ProbabilityPowering

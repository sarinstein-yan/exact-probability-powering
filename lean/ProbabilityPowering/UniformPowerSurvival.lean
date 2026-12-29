import ProbabilityPowering.MainTextCorollaries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-! # Uniform collision survival for every positive integer power

The index n denotes n+1 original source labels. The scale and survival are
defined for the original marked oracle, not a resampled reduced alphabet.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

def uniformPowerRoot (n k : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 / (k : ℝ))

def uniformPowerScale (n k : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 - 1 / (k : ℝ))

theorem uniformPowerRoot_pos (n k : ℕ) : 0 < uniformPowerRoot n k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem uniformPowerScale_pos (n k : ℕ) : 0 < uniformPowerScale n k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem uniformPowerRoot_pow (n k : ℕ) (hk : 0 < k) :
    uniformPowerRoot n k ^ k = (n : ℝ) + 1 := by
  simpa only [uniformPowerRoot, one_div] using
    (Real.rpow_inv_natCast_pow (x := (n : ℝ) + 1) (n := k) (by positivity) hk.ne')

theorem uniformPowerScale_eq_div (n k : ℕ) :
    uniformPowerScale n k = ((n : ℝ) + 1) / uniformPowerRoot n k := by
  rw [uniformPowerScale, Real.rpow_sub (by positivity), Real.rpow_one]
  rfl

theorem uniformPower_rate_identity (n k : ℕ) (t : ℝ) :
    ((n : ℝ) + 1)⁻¹ * (uniformPowerScale n k * t) = t / uniformPowerRoot n k := by
  rw [uniformPowerScale_eq_div]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

def uniformPowerSurvival (n k : ℕ) (t : ℝ) : ℝ :=
  collisionPhi k (t / uniformPowerRoot n k) ^ (n + 1)

theorem uniformPowerSurvival_nonneg (n k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ uniformPowerSurvival n k t :=
  pow_nonneg (collisionPhi_pos k hk (div_nonneg ht (uniformPowerRoot_pos n k).le)).le _

theorem uniformPowerSurvival_exp (n k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    uniformPowerSurvival n k t =
      Real.exp (-(t ^ k * normalizedCollisionLog k (t / uniformPowerRoot n k))) := by
  by_cases ht0 : t = 0
  · subst t
    simp [uniformPowerSurvival, collisionPhi, expPartial_at_zero k hk, hk.ne']
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [uniformPowerSurvival, collisionPhi_eq_exp_neg_log k hk
    (div_nonneg ht (uniformPowerRoot_pos n k).le), ← Real.exp_nat_mul,
    normalizedCollisionLog_eq_div_pow k hk (div_pos htpos (uniformPowerRoot_pos n k))]
  congr 1
  rw [div_pow, uniformPowerRoot_pow n k hk, Nat.cast_add, Nat.cast_one]
  field_simp

theorem tendsto_uniformPower_argument (k : ℕ) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun n : ℕ => t / uniformPowerRoot n k) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have he : 0 < 1 / (k : ℝ) := by positivity
  exact ((tendsto_rpow_atTop he).comp hn).const_div_atTop t

theorem tendsto_uniformPowerSurvival (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => uniformPowerSurvival n k t) atTop
      (𝓝 (Real.exp (-(t ^ k / (k.factorial : ℝ))))) := by
  have hz : Tendsto (fun n : ℕ => t / uniformPowerRoot n k) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_uniformPower_argument k hk t,
      Eventually.of_forall (fun n => div_nonneg ht (uniformPowerRoot_pos n k).le)⟩
  have hc := (continuousOn_normalizedCollisionLog k hk 0 (by simp)).tendsto.comp hz
  rw [normalizedCollisionLog_at_zero k hk] at hc
  have he := (Real.continuous_exp.tendsto _).comp (hc.const_mul (t ^ k)).neg
  simpa only [Function.comp_def, ← uniformPowerSurvival_exp _ k hk ht, mul_one_div] using he

end ProbabilityPowering

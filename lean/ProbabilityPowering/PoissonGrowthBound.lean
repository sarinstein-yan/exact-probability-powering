import ProbabilityPowering.GammaChernoff
import ProbabilityPowering.FactorialIntegralBound

set_option autoImplicit false

/-! # Quantitative missing mass of the collision survival function -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped Classical

theorem collisionPhi_succ (k : ℕ) (t : ℝ) :
    collisionPhi (k + 1) t = collisionPhi k t + Real.exp (-t) * t ^ k / (k.factorial : ℝ) := by
  rw [collisionPhi, expPartial_succ, mul_add]
  simp only [collisionPhi, mul_div_assoc]

theorem collisionPhi_complement_ge_mass (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) * t ^ k / (k.factorial : ℝ) ≤ 1 - collisionPhi k t := by
  have h := collisionPhi_le_one (k + 1) ht
  rw [collisionPhi_succ] at h
  linarith

theorem exp_neg_gammaRateFunction (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Real.exp (-(k : ℝ) * gammaRateFunction a) =
      Real.exp (-(a * k)) * a ^ k * (Real.exp 1) ^ k := by
  rw [show -(k : ℝ) * gammaRateFunction a =
    -(a * k) + (k : ℝ) * Real.log a + (k : ℝ) * 1 by unfold gammaRateFunction; ring,
    Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log ha]

theorem poisson_mass_ge_rate_bound (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) :
    Real.exp (-(k : ℝ) * gammaRateFunction a) / (Real.exp 1 * (k : ℝ)) ≤
      Real.exp (-(a * k)) * (a * k) ^ k / (k.factorial : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h := div_le_div_of_nonneg_left
    (show 0 ≤ Real.exp (-(a * k)) * (a * k) ^ k by positivity)
    (show (0 : ℝ) < k.factorial by positivity) (factorial_elementary_upper_bound k hk)
  convert h using 1
  rw [exp_neg_gammaRateFunction k a ha, mul_pow, div_pow]
  field_simp

theorem collisionPhi_complement_ge_rate_bound (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) :
    Real.exp (-(k : ℝ) * gammaRateFunction a) / (Real.exp 1 * (k : ℝ)) ≤
      1 - collisionPhi k (a * k) :=
  (poisson_mass_ge_rate_bound k hk a ha).trans
    (collisionPhi_complement_ge_mass k (a * k) (by positivity))

theorem collisionPhi_power_le_rate_bound (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) (m : ℕ) :
    collisionPhi k (a * k) ^ m ≤
      Real.exp (-((m : ℝ) *
        (Real.exp (-(k : ℝ) * gammaRateFunction a) / (Real.exp 1 * (k : ℝ))))) := by
  have hp := collisionPhi_pos k hk (show 0 ≤ a * (k : ℝ) by positivity)
  have hh := collisionPhi_complement_ge_rate_bound k hk a ha
  have he := Real.add_one_le_exp (collisionPhi k (a * k) - 1)
  have hc : collisionPhi k (a * k) ≤
      Real.exp (-(Real.exp (-(k : ℝ) * gammaRateFunction a) / (Real.exp 1 * (k : ℝ)))) := by
    apply (show collisionPhi k (a * k) ≤ Real.exp (collisionPhi k (a * k) - 1) by linarith).trans
    exact Real.exp_le_exp.mpr (by linarith)
  have h := pow_le_pow_left₀ hp.le hc m
  rw [← Real.exp_nat_mul] at h
  simpa only [mul_neg] using h

end ProbabilityPowering

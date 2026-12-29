import ProbabilityPowering.HypergeometricApproximation
import ProbabilityPowering.SubsetIntersectionMixture

set_option autoImplicit false

/-! # Uniform approximation on square-root size windows -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal Classical

theorem exp_difference_le_of_nonpos {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    Real.exp y - Real.exp x ≤ y - x := by
  have he : Real.exp y ≤ 1 := (Real.exp_le_one_iff).mpr hy
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y)) (Real.exp_pos y).le
  rw [← Real.exp_add, show y + (x - y) = x by ring] at h
  have hm := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy)
  nlinarith

theorem abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [exp_difference_le_of_nonpos h hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_difference_le_of_nonpos h hx

theorem hypergeometricAvoidance_toReal_pos {N a b : ℕ} (h : a + b ≤ N) :
    0 < (hypergeometricAvoidance N a b).toReal := by
  rw [hypergeometricAvoidance_product h]
  exact Finset.prod_pos (fun j hj => hypergeometric_factor_pos h (Finset.mem_range.mp hj))

theorem hypergeometricAvoidance_exponential_error {N a b : ℕ} (hN : 0 < N)
    (ha : 4 * a ≤ N) (hb : 2 * b ≤ N) :
    |(hypergeometricAvoidance N a b).toReal - Real.exp (-((a : ℝ) * b / N))| ≤
      (8 * (a : ℝ) ^ 2 * b + 2 * a * (b : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
  have hp := hypergeometricAvoidance_toReal_pos (show a + b ≤ N by omega)
  have hu : (hypergeometricAvoidance N a b).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hypergeometricAvoidance_le_one N a b)
  have hl := abs_exp_sub_exp_le_of_nonpos (Real.log_nonpos hp.le hu)
    (neg_nonpos.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b))
      (Nat.cast_nonneg N)))
  rw [Real.exp_log hp, sub_neg_eq_add] at hl
  exact hl.trans (hypergeometricAvoidance_log_approximation hN ha hb)

/-- The error tends to zero uniformly for both normalized sizes in [0,R]. -/
theorem hypergeometricAvoidance_window_error {N a b : ℕ} {R : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hlarge : 16 * R ^ 2 ≤ (N : ℝ))
    (ha : (a : ℝ) ≤ R * Real.sqrt (N : ℝ))
    (hb : (b : ℝ) ≤ R * Real.sqrt (N : ℝ)) :
    |(hypergeometricAvoidance N a b).toReal - Real.exp (-((a : ℝ) * b / N))| ≤
      10 * R ^ 3 / Real.sqrt (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have hRroot : 4 * R ≤ Real.sqrt (N : ℝ) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hRroot hs.le
  have ha4 : 4 * a ≤ N := by
    have hh : 4 * (a : ℝ) ≤ N := by nlinarith
    exact_mod_cast hh
  have hb4 : 4 * b ≤ N := by
    have hh : 4 * (b : ℝ) ≤ N := by nlinarith
    exact_mod_cast hh
  have hc : 0 ≤ R * Real.sqrt (N : ℝ) := mul_nonneg hR hs.le
  have hfirst : (a : ℝ) ^ 2 * b ≤ (R * Real.sqrt (N : ℝ)) ^ 2 * (R * Real.sqrt (N : ℝ)) :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg a) ha 2) hb (Nat.cast_nonneg b) (sq_nonneg _)
  have hsecond : (a : ℝ) * (b : ℝ) ^ 2 ≤ (R * Real.sqrt (N : ℝ)) * (R * Real.sqrt (N : ℝ)) ^ 2 :=
    mul_le_mul ha (pow_le_pow_left₀ (Nat.cast_nonneg b) hb 2) (sq_nonneg _) hc
  calc
    _ ≤ (8 * (a : ℝ) ^ 2 * b + 2 * a * (b : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
      hypergeometricAvoidance_exponential_error hN ha4 (by omega)
    _ ≤ 10 * (R * Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    _ = _ := by
      have hp : (N : ℝ) ^ 2 = Real.sqrt (N : ℝ) ^ 4 := by
        rw [show Real.sqrt (N : ℝ) ^ 4 = (Real.sqrt (N : ℝ) ^ 2) ^ 2 by ring, hs2]
      rw [hp]
      field_simp

end ProbabilityPowering

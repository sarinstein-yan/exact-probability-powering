import ProbabilityPowering.HypergeometricIntersection
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-! # Product and logarithmic control of the exact hypergeometric factor -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal Classical

theorem hypergeometricAvoidance_toReal (N a b : ℕ) :
    (hypergeometricAvoidance N a b).toReal =
      (Nat.choose (N - a) b : ℝ) / (Nat.choose N b : ℝ) := by
  simp only [hypergeometricAvoidance, ENNReal.toReal_div, ENNReal.toReal_natCast]

theorem hypergeometric_denominator_pos {N a b j : ℕ} (h : a + b ≤ N) (hj : j < b) :
    0 < (N : ℝ) - j := by
  apply sub_pos.mpr
  exact_mod_cast (show j < N by omega)

theorem hypergeometric_factor_pos {N a b j : ℕ} (h : a + b ≤ N) (hj : j < b) :
    0 < 1 - (a : ℝ) / ((N : ℝ) - j) := by
  have hd := hypergeometric_denominator_pos h hj
  apply sub_pos.mpr
  apply (div_lt_one hd).mpr
  have hh : (a : ℝ) + j < N := by exact_mod_cast (show a + j < N by omega)
  linarith

theorem hypergeometricAvoidance_product {N a b : ℕ} (h : a + b ≤ N) :
    (hypergeometricAvoidance N a b).toReal =
      ∏ j ∈ Finset.range b, (1 - (a : ℝ) / ((N : ℝ) - j)) := by
  rw [hypergeometricAvoidance_toReal]
  have hf : (b.factorial : ℝ) ≠ 0 := by positivity
  have hc : (Nat.choose N b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show b ≤ N by omega)).ne'
  calc
    (Nat.choose (N - a) b : ℝ) / (Nat.choose N b : ℝ) =
        ((N - a).descFactorial b : ℝ) / (N.descFactorial b : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, Nat.cast_mul]
      field_simp
    _ = (∏ j ∈ Finset.range b, ((N - a - j : ℕ) : ℝ)) /
        (∏ j ∈ Finset.range b, ((N - j : ℕ) : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
        Nat.cast_prod, Nat.cast_prod]
    _ = _ := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hjb := Finset.mem_range.mp hj
      have hd := hypergeometric_denominator_pos h hjb
      rw [Nat.cast_sub (by omega : j ≤ N - a), Nat.cast_sub (by omega : a ≤ N),
        Nat.cast_sub (by omega : j ≤ N)]
      field_simp
      ring

theorem hypergeometricAvoidance_log {N a b : ℕ} (h : a + b ≤ N) :
    Real.log (hypergeometricAvoidance N a b).toReal =
      ∑ j ∈ Finset.range b, Real.log (1 - (a : ℝ) / ((N : ℝ) - j)) := by
  rw [hypergeometricAvoidance_product h]
  exact Real.log_prod (fun j hj => (hypergeometric_factor_pos h (Finset.mem_range.mp hj)).ne')

theorem log_one_sub_add_error {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have ha : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have ht := Real.abs_log_sub_add_sum_range_le ha 1
  have hs : |Real.log (1 - x) + x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_of_nonneg hx, add_comm] using ht
  apply hs.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - x)).mpr
  have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)
  nlinarith

theorem hypergeometricAvoidance_log_error {N a b : ℕ} (h : a + b ≤ N)
    (hh : ∀ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j) ≤ 1 / 2) :
    |Real.log (hypergeometricAvoidance N a b).toReal +
      ∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)| ≤
        2 * ∑ j ∈ Finset.range b, ((a : ℝ) / ((N : ℝ) - j)) ^ 2 := by
  rw [hypergeometricAvoidance_log h, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range b, |Real.log (1 - (a : ℝ) / ((N : ℝ) - j)) +
        (a : ℝ) / ((N : ℝ) - j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range b, 2 * ((a : ℝ) / ((N : ℝ) - j)) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact log_one_sub_add_error
        (div_nonneg (Nat.cast_nonneg a) (hypergeometric_denominator_pos h (Finset.mem_range.mp hj)).le)
        (hh j hj)
    _ = _ := (Finset.mul_sum _ _ _).symm

end ProbabilityPowering
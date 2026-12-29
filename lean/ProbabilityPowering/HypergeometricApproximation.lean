import ProbabilityPowering.HypergeometricProduct

set_option autoImplicit false

/-! # Explicit logarithmic approximation of the finite hypergeometric factor -/

noncomputable section

namespace ProbabilityPowering

open scoped Classical

theorem hypergeometric_term_le {N a b j : ℕ} (hN : 0 < N)
    (ha : 4 * a ≤ N) (hb : 2 * b ≤ N) (hj : j < b) :
    0 ≤ (a : ℝ) / ((N : ℝ) - j) ∧
      (a : ℝ) / ((N : ℝ) - j) ≤ 2 * a / N ∧
      (a : ℝ) / ((N : ℝ) - j) ≤ 1 / 2 := by
  have hsum : a + b ≤ N := by omega
  have hd := hypergeometric_denominator_pos hsum hj
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hhalf : 2 * (j : ℝ) ≤ N := by exact_mod_cast (show 2 * j ≤ N by omega)
  have hratio : (a : ℝ) / ((N : ℝ) - j) ≤ 2 * a / N := by
    apply (div_le_div_iff₀ hd hn).mpr
    have hm := mul_nonneg (Nat.cast_nonneg a) (show 0 ≤ (N : ℝ) - 2 * j by linarith)
    nlinarith
  have hlast : (2 * (a : ℝ)) / N ≤ 1 / 2 := by
    apply (div_le_iff₀ hn).mpr
    have hh : 4 * (a : ℝ) ≤ N := by exact_mod_cast ha
    linarith
  exact ⟨div_nonneg (Nat.cast_nonneg a) hd.le, hratio, hratio.trans hlast⟩

theorem hypergeometric_term_correction {N a b j : ℕ} (hN : 0 < N)
    (ha : 4 * a ≤ N) (hb : 2 * b ≤ N) (hj : j < b) :
    0 ≤ (a : ℝ) / ((N : ℝ) - j) - (a : ℝ) / N ∧
      (a : ℝ) / ((N : ℝ) - j) - (a : ℝ) / N ≤ 2 * a * b / (N : ℝ) ^ 2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd := hypergeometric_denominator_pos (show a + b ≤ N by omega) hj
  have hx := hypergeometric_term_le hN ha hb hj
  have he : (a : ℝ) / ((N : ℝ) - j) - (a : ℝ) / N =
      ((a : ℝ) / ((N : ℝ) - j)) * ((j : ℝ) / N) := by
    field_simp
    ring
  rw [he]
  constructor
  · exact mul_nonneg hx.1 (div_nonneg (Nat.cast_nonneg j) hn.le)
  · calc
      _ ≤ (2 * (a : ℝ) / N) * ((b : ℝ) / N) := by
        apply mul_le_mul hx.2.1
        · exact div_le_div_of_nonneg_right (by exact_mod_cast hj.le) hn.le
        · exact div_nonneg (Nat.cast_nonneg j) hn.le
        · positivity
      _ = _ := by ring

theorem hypergeometric_sum_correction {N a b : ℕ} (hN : 0 < N)
    (ha : 4 * a ≤ N) (hb : 2 * b ≤ N) :
    0 ≤ (∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) - (a : ℝ) * b / N ∧
      (∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) - (a : ℝ) * b / N ≤
        2 * a * (b : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
  have he : (∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) - (a : ℝ) * b / N =
      ∑ j ∈ Finset.range b, ((a : ℝ) / ((N : ℝ) - j) - (a : ℝ) / N) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro j hj
    exact (hypergeometric_term_correction hN ha hb (Finset.mem_range.mp hj)).1
  · calc
      _ ≤ ∑ _j ∈ Finset.range b, 2 * (a : ℝ) * b / (N : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hypergeometric_term_correction hN ha hb (Finset.mem_range.mp hj)).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- A uniform finite-source error bound, before selecting a square-root window. -/
theorem hypergeometricAvoidance_log_approximation {N a b : ℕ} (hN : 0 < N)
    (ha : 4 * a ≤ N) (hb : 2 * b ≤ N) :
    |Real.log (hypergeometricAvoidance N a b).toReal + (a : ℝ) * b / N| ≤
      (8 * (a : ℝ) ^ 2 * b + 2 * a * (b : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
  have hsum : a + b ≤ N := by omega
  have hlog := hypergeometricAvoidance_log_error hsum
    (fun j hj => (hypergeometric_term_le hN ha hb (Finset.mem_range.mp hj)).2.2)
  have hsq : (∑ j ∈ Finset.range b, ((a : ℝ) / ((N : ℝ) - j)) ^ 2) ≤
      (b : ℝ) * (2 * a / N) ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range b, (2 * (a : ℝ) / N) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have ht := hypergeometric_term_le hN ha hb (Finset.mem_range.mp hj)
        exact pow_le_pow_left₀ ht.1 ht.2.1 2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc := hypergeometric_sum_correction hN ha hb
  have he : Real.log (hypergeometricAvoidance N a b).toReal + (a : ℝ) * b / N =
      (Real.log (hypergeometricAvoidance N a b).toReal +
        ∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) -
      ((∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) - (a : ℝ) * b / N) := by ring
  rw [he]
  calc
    _ ≤ |Real.log (hypergeometricAvoidance N a b).toReal +
        ∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)| +
        |(∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) - (a : ℝ) * b / N| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (Real.log (hypergeometricAvoidance N a b).toReal +
          ∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) 0
          ((∑ j ∈ Finset.range b, (a : ℝ) / ((N : ℝ) - j)) - (a : ℝ) * b / N)
    _ ≤ 2 * ((b : ℝ) * (2 * a / N) ^ 2) + 2 * a * (b : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      apply add_le_add (hlog.trans (mul_le_mul_of_nonneg_left hsq (by norm_num)))
      rw [abs_of_nonneg hc.1]
      exact hc.2
    _ = _ := by ring

end ProbabilityPowering

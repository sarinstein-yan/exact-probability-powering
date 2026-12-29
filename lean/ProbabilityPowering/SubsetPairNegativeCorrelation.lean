import ProbabilityPowering.SubsetFactorialMoments

set_option autoImplicit false

/-! # Negative pair correlation for finite uniform subsets and intersections -/

noncomputable section
namespace ProbabilityPowering
open scoped Classical

def subsetIntersectionMean {m : ℕ} (N : ℕ) (d : Fin m → ℕ) : ℝ :=
  (N : ℝ) * ∏ i, ((d i : ℝ) / (N : ℝ))

theorem subsetIntersectionMean_nonneg {m : ℕ} (N : ℕ) (d : Fin m → ℕ) :
    0 ≤ subsetIntersectionMean N d := by
  apply mul_nonneg (Nat.cast_nonneg _)
  exact Finset.prod_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem subsetIntersectionMean_eq_ratio {m : ℕ} (hm : 0 < m)
    (N : ℕ) (hN : 0 < N) (d : Fin m → ℕ) :
    subsetIntersectionMean N d = (∏ i, (d i : ℝ)) / (N : ℝ) ^ (m - 1) :=
  mul_prod_div_eq_prod_div_pow hm _ (by exact_mod_cast hN.ne') _

theorem uniformSubset_pair_ratio_le_square (N d : ℕ) (hN : 2 ≤ N) (hd : d ≤ N) :
    (Nat.descFactorial d 2 : ℝ) / (Nat.descFactorial N 2 : ℝ) ≤ ((d : ℝ) / (N : ℝ)) ^ 2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hdN : (d : ℝ) ≤ N := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [Nat.cast_descFactorial_two, Nat.cast_descFactorial_two, div_pow]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))).mpr
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hdN)]

theorem subsetIntersection_second_factorial_le {m : ℕ} (hm : 0 < m)
    (N : ℕ) (hN : 2 ≤ N) (d : Fin m → ℕ) (hd : ∀ i, d i ≤ N) :
    (∏ i, (Nat.descFactorial (d i) 2 : ℝ)) /
      (Nat.descFactorial N 2 : ℝ) ^ (m - 1) ≤ (subsetIntersectionMean N d) ^ 2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hne : (Nat.descFactorial N 2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hN).ne'
  rw [← mul_prod_div_eq_prod_div_pow hm _ hne]
  have hp : (∏ i, (Nat.descFactorial (d i) 2 : ℝ) / (Nat.descFactorial N 2 : ℝ)) ≤
      ∏ i, ((d i : ℝ) / (N : ℝ)) ^ 2 := by
    apply Finset.prod_le_prod
    · intro i _
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro i _
      exact uniformSubset_pair_ratio_le_square N (d i) hN (hd i)
  have hnle : (Nat.descFactorial N 2 : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [Nat.cast_descFactorial_two]
    nlinarith
  calc
    _ ≤ (N : ℝ) ^ 2 * ∏ i, ((d i : ℝ) / (N : ℝ)) ^ 2 :=
      mul_le_mul hnle hp
        (Finset.prod_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (sq_nonneg _)
    _ = _ := by rw [Finset.prod_pow, subsetIntersectionMean, mul_pow]

end ProbabilityPowering

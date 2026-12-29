import ProbabilityPowering.GroupRejection
import ProbabilityPowering.UniformSquareSurvival

set_option autoImplicit false

/-! # Exact and order bounds for group rejection on uniform inputs -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal

theorem uniformSource_power_sum (n k : ℕ) (hk : 0 < k) :
    realPowerSum (uniformSource n) k = (((n : ℝ) + 1) ^ (k - 1))⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [realPowerSum_eq_tsum, tsum_fintype]
  simp only [uniformSource_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.succ_sub_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  calc
    ((n : ℝ) + 1) * ((((n : ℝ) + 1)⁻¹) ^ m * ((n : ℝ) + 1)⁻¹) =
        (((n : ℝ) + 1)⁻¹) ^ m * (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, mul_one, inv_pow]

theorem meanGroupOracleCost_uniform_square (n : ℕ) :
    meanGroupOracleCost (uniformSource n) 2 (by decide) = 2 * ((n : ℝ) + 1) := by
  rw [meanGroupOracleCost_square, uniformSource_square_sum, div_inv_eq_mul]

/-- Explicit constants establishing the introduction's Theta_k(N^(k-1))
claim, with N=n+1 and fixed k>=2. -/
theorem meanGroupOracleCost_uniform_bounds (n k : ℕ) (hk : 2 ≤ k) :
    2 * ((n : ℝ) + 1) ^ (k - 1) ≤
        meanGroupOracleCost (uniformSource n) k (by omega) ∧
      meanGroupOracleCost (uniformSource n) k (by omega) ≤
        (k : ℝ) * ((n : ℝ) + 1) ^ (k - 1) := by
  let p := uniformSource n
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2) :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hsum1 : (∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2)) ≤
      ((k - 2 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k - 2), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [realPowerSum, ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (powerSum_le_one p (show 0 < j + 2 by omega))
      _ = _ := by simp
  have hcast : 2 + ((k - 2 : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast (show 2 + (k - 2) = k by omega)
  have hu : 2 + (∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2)) ≤ (k : ℝ) := by
    linarith
  have hp : 0 ≤ ((n : ℝ) + 1) ^ (k - 1) := by positivity
  rw [meanGroupOracleCost_formula (uniformSource n) hk,
    uniformSource_power_sum n k (by omega), div_inv_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) hp,
    mul_le_mul_of_nonneg_right hu hp⟩

end ProbabilityPowering

import ProbabilityPowering.JointGrowthConstants
import ProbabilityPowering.PoissonGrowthBound

set_option autoImplicit false

/-! # The actual ceiling population and finite-power growth estimates -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set
open scoped Classical

def jointGrowthPopulation (k : ℕ) : ℕ := ⌈Real.exp (jointGrowthC * (k : ℝ))⌉₊

theorem jointGrowth_exp_at_four_gt_four : (4 : ℝ) < Real.exp (jointGrowthC * 4) := by
  have h : (4 : ℝ) < ∑ r ∈ Finset.range 5, (36 / 25 : ℝ) ^ r / (r.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h' := h.trans_le (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 36 / 25) 5)
  simpa only [jointGrowthC, show (9 / 25 : ℝ) * 4 = 36 / 25 by norm_num] using h'

theorem jointGrowth_exp_ge_four (k : ℕ) (hk : 4 ≤ k) :
    (4 : ℝ) ≤ Real.exp (jointGrowthC * (k : ℝ)) := by
  apply jointGrowth_exp_at_four_gt_four.le.trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num [jointGrowthC])

theorem jointGrowthPopulation_ge_four (k : ℕ) (hk : 4 ≤ k) : 4 ≤ jointGrowthPopulation k := by
  have h := (jointGrowth_exp_ge_four k hk).trans (Nat.le_ceil (Real.exp (jointGrowthC * (k : ℝ))))
  exact_mod_cast h

theorem jointGrowthPopulation_sub_two_lower (k : ℕ) (hk : 4 ≤ k) :
    Real.exp (jointGrowthC * (k : ℝ)) / 2 ≤ ((jointGrowthPopulation k - 2 : ℕ) : ℝ) := by
  have hn := jointGrowthPopulation_ge_four k hk
  have he := jointGrowth_exp_ge_four k hk
  have hc := Nat.le_ceil (Real.exp (jointGrowthC * (k : ℝ)))
  change Real.exp (jointGrowthC * (k : ℝ)) ≤ (jointGrowthPopulation k : ℝ) at hc
  rw [Nat.cast_sub (by omega : 2 ≤ jointGrowthPopulation k), Nat.cast_ofNat]
  linarith

theorem jointGrowthPopulation_sub_two_upper (k : ℕ) :
    ((jointGrowthPopulation k - 2 : ℕ) : ℝ) ≤ Real.exp (jointGrowthC * (k : ℝ)) := by
  by_cases hn : 2 ≤ jointGrowthPopulation k
  · have hc := Nat.ceil_lt_add_one (Real.exp_pos (jointGrowthC * (k : ℝ))).le
    change (jointGrowthPopulation k : ℝ) < Real.exp (jointGrowthC * (k : ℝ)) + 1 at hc
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega : jointGrowthPopulation k ≤ 2), Nat.cast_zero]
    exact (Real.exp_pos _).le

theorem jointGrowth_middle_exponent (k : ℕ) :
    Real.exp (jointGrowthC * (k : ℝ)) / 2 *
      (Real.exp (-(k : ℝ) * gammaRateFunction jointGrowthA) / (Real.exp 1 * (k : ℝ))) =
      Real.exp (jointGrowthBeta * (k : ℝ)) / (2 * Real.exp 1 * (k : ℝ)) := by
  have he : Real.exp (jointGrowthC * (k : ℝ)) *
      Real.exp (-(k : ℝ) * gammaRateFunction jointGrowthA) = Real.exp (jointGrowthBeta * (k : ℝ)) := by
    rw [← Real.exp_add, jointGrowthBeta_eq_rate]
    congr 1
    ring
  calc
    _ = (Real.exp (jointGrowthC * (k : ℝ)) *
        Real.exp (-(k : ℝ) * gammaRateFunction jointGrowthA)) / (2 * Real.exp 1 * (k : ℝ)) := by ring
    _ = _ := by rw [he]

theorem jointGrowth_middle_bound (k : ℕ) (hk : 4 ≤ k) :
    collisionPhi k (jointGrowthA * (k : ℝ)) ^ (jointGrowthPopulation k - 2) ≤
      Real.exp (-(Real.exp (jointGrowthBeta * (k : ℝ)) / (2 * Real.exp 1 * (k : ℝ)))) := by
  have h := collisionPhi_power_le_rate_bound k (by omega) jointGrowthA
    (by norm_num [jointGrowthA]) (jointGrowthPopulation k - 2)
  apply h.trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [← jointGrowth_middle_exponent]
  exact mul_le_mul_of_nonneg_right (jointGrowthPopulation_sub_two_lower k hk) (by positivity)

theorem jointGrowth_first_factor (k : ℕ) :
    2 * (1 / 2 : ℝ) ^ k * Real.exp (-(k : ℝ) * gammaRateFunction (3 / 4)) =
      2 * Real.exp (-(jointGrowthGamma * (k : ℝ))) := by
  have hp : (1 / 2 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  rw [hp, mul_assoc, ← Real.exp_add, jointGrowthGamma_eq_rate]
  congr 2
  ring

theorem jointGrowth_first_bound (k : ℕ) (hk : 0 < k) :
    2 * (1 / 2 : ℝ) ^ k *
      (gammaMeasure (k : ℝ) 1).real (Iic ((3 / 4 : ℝ) * k)) ≤
      2 * Real.exp (-(jointGrowthGamma * (k : ℝ))) := by
  rw [← jointGrowth_first_factor]
  exact mul_le_mul_of_nonneg_left (gamma_lower_tail_three_quarters k hk) (by positivity)

theorem jointGrowth_last_bound (k : ℕ) :
    ((jointGrowthPopulation k - 2 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k ≤
      Real.exp (-(jointGrowthEta * (k : ℝ))) := by
  have h := mul_le_mul_of_nonneg_right (jointGrowthPopulation_sub_two_upper k)
    (show 0 ≤ (1 / 3 : ℝ) ^ k by positivity)
  have hp : (1 / 3 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 3) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    simp [one_div, inv_pow]
  rw [hp, ← Real.exp_add] at h
  convert h using 1
  congr 1
  unfold jointGrowthC jointGrowthEta
  ring

end ProbabilityPowering

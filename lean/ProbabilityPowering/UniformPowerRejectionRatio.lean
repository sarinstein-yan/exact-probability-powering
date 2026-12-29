import ProbabilityPowering.UniformPowerStoppingLimit
import ProbabilityPowering.GroupUniformCost
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

set_option autoImplicit false

/-! # Early-abort rejection versus the exact collision-map sampler -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Filter
open scoped Topology Classical

theorem tendsto_uniformSource_power_sum_zero (j : ℕ) :
    Tendsto (fun n => realPowerSum (uniformSource n) (j + 2)) atTop (𝓝 (0 : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : j + 1 ≠ 0)).comp hn
  simpa only [uniformSource_power_sum _ (j + 2) (by omega),
    show j + 2 - 1 = j + 1 by omega, Function.comp_def] using
    tendsto_inv_atTop_zero.comp hp

theorem meanGroupOracleCost_uniform_normalized (n k : ℕ) (hk : 2 ≤ k) :
    meanGroupOracleCost (uniformSource n) k (by omega) / ((n : ℝ) + 1) ^ (k - 1) =
      2 + ∑ j ∈ Finset.range (k - 2), realPowerSum (uniformSource n) (j + 2) := by
  rw [meanGroupOracleCost_formula (uniformSource n) hk,
    uniformSource_power_sum n k (by omega), div_inv_eq_mul]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem tendsto_meanGroupOracleCost_uniform_normalized (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => meanGroupOracleCost (uniformSource n) k (by omega) /
      ((n : ℝ) + 1) ^ (k - 1)) atTop (𝓝 (2 : ℝ)) := by
  have hs := tendsto_finset_sum (Finset.range (k - 2))
    (fun j _ => tendsto_uniformSource_power_sum_zero j)
  simpa only [meanGroupOracleCost_uniform_normalized _ k hk,
    Finset.sum_const_zero, add_zero] using tendsto_const_nhds.add hs

def uniformPowerCostCoefficient (k : ℕ) : ℝ :=
  ((k : ℝ) + 1 - uniformPowerCoalescenceConstant k) *
    ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)))

theorem uniformPowerCostCoefficient_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < uniformPowerCostCoefficient k := by
  have hr := (uniformPowerCoalescenceConstant_unit k (by omega)).2
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold uniformPowerCostCoefficient
  apply mul_pos (by linarith)
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.Gamma_pos_of_pos (by positivity))

theorem uniformPower_rejection_scale_identity (n k : ℕ) (hk : 2 ≤ k) :
    ((n : ℝ) + 1) ^ (k - 1) = uniformPowerScale n k *
      ((n : ℝ) + 1) ^ ((k : ℝ) - 2 + 1 / (k : ℝ)) := by
  rw [uniformPowerScale, ← Real.rpow_add (by positivity)]
  have hcast : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  rw [show 1 - 1 / (k : ℝ) + ((k : ℝ) - 2 + 1 / (k : ℝ)) = (k : ℝ) - 1 by ring,
    hcast, Real.rpow_natCast]

theorem uniformPower_rejection_ratio_normalized (n k : ℕ) (hk : 2 ≤ k) :
    (meanGroupOracleCost (uniformSource n) k (by omega) / meanOracleCost (uniformSource n) k) /
      ((n : ℝ) + 1) ^ ((k : ℝ) - 2 + 1 / (k : ℝ)) =
    (meanGroupOracleCost (uniformSource n) k (by omega) / ((n : ℝ) + 1) ^ (k - 1)) /
      (meanOracleCost (uniformSource n) k / uniformPowerScale n k) := by
  rw [uniformPower_rejection_scale_identity n k hk]
  by_cases hz : meanOracleCost (uniformSource n) k = 0
  · simp [hz]
  · have hb := (uniformPowerScale_pos n k).ne'
    have hq : ((n : ℝ) + 1) ^ ((k : ℝ) - 2 + 1 / (k : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp

/-- The normalized ratio tends to the manuscript's strictly positive coefficient.
Equivalently G_k(N)/E[N_N] is asymptotic to 2*N^(k-2+1/k)/c_k. -/
theorem tendsto_uniformPower_rejection_ratio (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n =>
      (meanGroupOracleCost (uniformSource n) k (by omega) / meanOracleCost (uniformSource n) k) /
        ((n : ℝ) + 1) ^ ((k : ℝ) - 2 + 1 / (k : ℝ))) atTop
      (𝓝 (2 / uniformPowerCostCoefficient k)) := by
  simpa only [uniformPower_rejection_ratio_normalized _ k hk, uniformPowerCostCoefficient] using
    (tendsto_meanGroupOracleCost_uniform_normalized k hk).div
      (tendsto_uniformPowerMeanOracleCost_ratio k hk) (uniformPowerCostCoefficient_pos k hk).ne'

theorem uniformPower_cost_isEquivalent (k : ℕ) (hk : 2 ≤ k) :
    Asymptotics.IsEquivalent atTop (fun n => meanOracleCost (uniformSource n) k)
      (fun n => uniformPowerCostCoefficient k * uniformPowerScale n k) := by
  have h := (Asymptotics.isEquivalent_const_iff_tendsto
    (uniformPowerCostCoefficient_pos k hk).ne').mpr (tendsto_uniformPowerMeanOracleCost_ratio k hk)
  have he := h.mul (Asymptotics.IsEquivalent.refl (u := fun n => uniformPowerScale n k))
  exact he.congr_left (Eventually.of_forall (fun n =>
    div_mul_cancel₀ _ (uniformPowerScale_pos n k).ne'))

theorem uniformPower_rejection_ratio_isEquivalent (k : ℕ) (hk : 2 ≤ k) :
    Asymptotics.IsEquivalent atTop
      (fun n => meanGroupOracleCost (uniformSource n) k (by omega) / meanOracleCost (uniformSource n) k)
      (fun n => (2 / uniformPowerCostCoefficient k) *
        ((n : ℝ) + 1) ^ ((k : ℝ) - 2 + 1 / (k : ℝ))) := by
  have hc : 2 / uniformPowerCostCoefficient k ≠ 0 := (div_pos (by norm_num)
    (uniformPowerCostCoefficient_pos k hk)).ne'
  have h := (Asymptotics.isEquivalent_const_iff_tendsto hc).mpr
    (tendsto_uniformPower_rejection_ratio k hk)
  have he := h.mul (Asymptotics.IsEquivalent.refl
    (u := fun n : ℕ => ((n : ℝ) + 1) ^ ((k : ℝ) - 2 + 1 / (k : ℝ))))
  exact he.congr_left (Eventually.of_forall (fun n =>
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) _).ne'))

end ProbabilityPowering

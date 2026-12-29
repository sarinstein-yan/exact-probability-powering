import ProbabilityPowering.UniformPowerTailLimit
import Mathlib.Analysis.Asymptotics.Lemmas

set_option autoImplicit false

/-! # The manuscript's inverse-root rate for the full late expectation tail -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

theorem uniformPowerExemptMass_isBigO (k : ℕ) (hk : 2 ≤ k) :
    (fun n => uniformPowerExemptMass n k (by omega)) =O[atTop]
      (fun n => 1 / uniformPowerRoot n k) := by
  apply isBigO_of_div_tendsto_nhds
    (Eventually.of_forall (fun n hn => False.elim
      ((one_div_ne_zero (uniformPowerRoot_pos n k).ne') hn)))
    ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)))
  change Tendsto (fun n => uniformPowerExemptMass n k (by omega) / (1 / uniformPowerRoot n k))
    atTop (𝓝 ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ))))
  simpa only [one_div, div_inv_eq_mul] using tendsto_uniformPowerExemptMass_scaled k hk

theorem uniformPowerPairSurvival_isBigO (k : ℕ) (hk : 2 ≤ k) :
    (fun n => uniformPowerPairSurvival n k (by omega)) =O[atTop]
      (fun n => 1 / uniformPowerRoot n k) := by
  have hb : (fun n => uniformPowerPairSurvival n k (by omega)) =O[atTop]
      (fun n => 2 * uniformPowerExemptMass n k (by omega)) := by
    apply IsBigO.of_bound'
    apply Eventually.of_forall
    intro n
    rw [Real.norm_of_nonneg (uniformPowerPairSurvival_nonneg n k (by omega)),
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (uniformPowerExemptMass_nonneg n k (by omega)))]
    exact uniformPowerPairSurvival_le_twice_exempt n k (by omega)
  exact hb.trans ((uniformPowerExemptMass_isBigO k hk).const_mul_left 2)

theorem uniformPowerTailRemainder_eventually_le (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, uniformPowerTailRemainder n k (by omega) ≤
      (2 * (uniformPowerImageBound k : ℝ)) * uniformPowerPairSurvival n k (by omega) := by
  filter_upwards [(tendsto_uniformPowerPairSurvival k hk).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hd : 0 < 1 - uniformPowerPairSurvival n k (by omega) := by linarith
  have hi : (1 - uniformPowerPairSurvival n k (by omega))⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hd]
    linarith
  calc
    _ ≤ (uniformPowerImageBound k : ℝ) * uniformPowerPairSurvival n k (by omega) /
        (1 - uniformPowerPairSurvival n k (by omega)) := uniformPowerTailRemainder_le n k hk
    _ ≤ (uniformPowerImageBound k : ℝ) * uniformPowerPairSurvival n k (by omega) * 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hi
        (mul_nonneg (Nat.cast_nonneg _) (uniformPowerPairSurvival_nonneg n k (by omega)))
    _ = _ := by ring

theorem uniformPowerTailRemainder_isBigO (k : ℕ) (hk : 2 ≤ k) :
    (fun n => uniformPowerTailRemainder n k (by omega)) =O[atTop]
      (fun n => 1 / uniformPowerRoot n k) := by
  have hb : (fun n => uniformPowerTailRemainder n k (by omega)) =O[atTop]
      (fun n => uniformPowerPairSurvival n k (by omega)) := by
    apply IsBigO.of_bound (2 * (uniformPowerImageBound k : ℝ))
    filter_upwards [uniformPowerTailRemainder_eventually_le k hk] with n hn
    simpa only [Real.norm_of_nonneg (uniformPowerTailRemainder_nonneg n k (by omega)),
      Real.norm_of_nonneg (uniformPowerPairSurvival_nonneg n k (by omega))] using hn
  exact hb.trans (uniformPowerPairSurvival_isBigO k hk)

end ProbabilityPowering

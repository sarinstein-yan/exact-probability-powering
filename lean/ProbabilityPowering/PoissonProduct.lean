import ProbabilityPowering.PoissonSurvival
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false

/-!
# Infinite collision-survival products

Nonnegative rates need not sum to one. A finite positive power sum suffices.
In particular these analytic bounds apply to every positive-rate subcollection
used in the pair-contraction argument. The product is proved convergent before
it is identified with an exponential or bounded.
-/

noncomputable section

namespace ProbabilityPowering

variable {ι : Type*} {k : ℕ} {rate : ι → ℝ} {a t : ℝ}

theorem rate_le_power_scale (hk : 0 < k) (hr : ∀ i, 0 ≤ rate i) (ha : 0 < a)
    (hs : HasSum (fun i => rate i ^ k) (a ^ k)) (i : ι) : rate i ≤ a := by
  exact (pow_le_pow_iff_left₀ (hr i) ha.le hk.ne').mp
    (le_hasSum hs i (fun j _ => pow_nonneg (hr j) k))

theorem hasSum_scaled_power (hs : HasSum (fun i => rate i ^ k) (a ^ k)) (t : ℝ) :
    HasSum (fun i => (rate i * t) ^ k / (k.factorial : ℝ))
      ((a * t) ^ k / (k.factorial : ℝ)) := by
  simpa only [mul_pow, mul_div_assoc] using hs.mul_right (t ^ k / (k.factorial : ℝ))

theorem summable_collisionLog (hk : 0 < k) (hr : ∀ i, 0 ≤ rate i) (ht : 0 ≤ t)
    (hs : HasSum (fun i => rate i ^ k) (a ^ k)) :
    Summable (fun i => collisionLog k (rate i * t)) := by
  exact Summable.of_nonneg_of_le
    (fun i => collisionLog_nonneg k hk (mul_nonneg (hr i) ht))
    (fun i => collisionLog_le_power k hk (mul_nonneg (hr i) ht))
    (hasSum_scaled_power hs t).summable

theorem tsum_collisionLog_le (hk : 0 < k) (hr : ∀ i, 0 ≤ rate i) (ht : 0 ≤ t)
    (hs : HasSum (fun i => rate i ^ k) (a ^ k)) :
    (∑' i, collisionLog k (rate i * t)) ≤ (a * t) ^ k / (k.factorial : ℝ) := by
  exact hasSum_le (fun i => collisionLog_le_power k hk (mul_nonneg (hr i) ht))
    (summable_collisionLog hk hr ht hs).hasSum (hasSum_scaled_power hs t)

theorem collisionLog_le_tsum (hk : 0 < k) (hr : ∀ i, 0 ≤ rate i) (ha : 0 < a)
    (ht : 0 ≤ t) (hs : HasSum (fun i => rate i ^ k) (a ^ k)) :
    collisionLog k (a * t) ≤ ∑' i, collisionLog k (rate i * t) := by
  have hp (i : ι) : (rate i / a) ^ k * collisionLog k (a * t) ≤
      collisionLog k (rate i * t) := by
    have hi := collisionLog_scale k hk (div_nonneg (hr i) ha.le)
      ((div_le_one ha).mpr (rate_le_power_scale hk hr ha hs i)) (mul_nonneg ha.le ht)
    simpa only [← mul_assoc, div_mul_cancel₀ _ ha.ne'] using hi
  have hl : HasSum (fun i => (rate i / a) ^ k * collisionLog k (a * t))
      (collisionLog k (a * t)) := by
    simpa only [div_pow, div_self (pow_ne_zero k ha.ne'), one_mul] using
      (hs.div_const (a ^ k)).mul_right (collisionLog k (a * t))
  exact hasSum_le hp hl (summable_collisionLog hk hr ht hs).hasSum

theorem hasProd_collisionPhi (hk : 0 < k) (hr : ∀ i, 0 ≤ rate i) (ht : 0 ≤ t)
    (hs : HasSum (fun i => rate i ^ k) (a ^ k)) :
    HasProd (fun i => collisionPhi k (rate i * t))
      (Real.exp (-(∑' i, collisionLog k (rate i * t)))) := by
  have hp := (summable_collisionLog hk hr ht hs).hasSum.neg.rexp
  simpa only [Function.comp_def, ← collisionPhi_eq_exp_neg_log k hk
    (mul_nonneg (hr _) ht)] using hp

theorem tprod_collisionPhi_bounds (hk : 0 < k) (hr : ∀ i, 0 ≤ rate i) (ha : 0 < a)
    (ht : 0 ≤ t) (hs : HasSum (fun i => rate i ^ k) (a ^ k)) :
    Real.exp (-((a * t) ^ k / (k.factorial : ℝ))) ≤
      ∏' i, collisionPhi k (rate i * t) ∧
    (∏' i, collisionPhi k (rate i * t)) ≤ collisionPhi k (a * t) := by
  rw [(hasProd_collisionPhi hk hr ht hs).tprod_eq,
    collisionPhi_eq_exp_neg_log k hk (mul_nonneg ha.le ht)]
  exact ⟨Real.exp_le_exp.mpr (neg_le_neg (tsum_collisionLog_le hk hr ht hs)),
    Real.exp_le_exp.mpr (neg_le_neg (collisionLog_le_tsum hk hr ha ht hs))⟩

end ProbabilityPowering

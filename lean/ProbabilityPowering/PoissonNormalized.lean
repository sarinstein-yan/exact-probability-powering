import ProbabilityPowering.PoissonSurvival
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

/-!
# The normalized logarithm integral and its continuous zero extension

The integral defines the extension. At positive arguments it equals f_k(z)/z^k;
at zero its value is 1/k!, independently of the totalized quotient at zero.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped Topology Interval

theorem continuousOn_normalizedKernel (k : ℕ) (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun u : ℝ => u ^ (k - 1) / expPartial k (z * u)) (Icc 0 1) := by
  exact (continuousOn_id.pow (k - 1)).div
    ((continuous_expPartial k).comp (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => (expPartial_pos k hk (mul_nonneg hz hu.1)).ne')

theorem intervalIntegrable_normalizedKernel (k : ℕ) (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    IntervalIntegrable (fun u : ℝ => u ^ (k - 1) / expPartial k (z * u)) volume 0 1 :=
  (continuousOn_normalizedKernel k hk hz).intervalIntegrable_of_Icc (by norm_num)

theorem collisionLog_div_pow_integral_succ (n : ℕ) {z : ℝ} (hz : 0 < z) :
    collisionLog (n + 1) z / z ^ (n + 1) =
      1 / (n.factorial : ℝ) *
        ∫ u : ℝ in 0..1, u ^ n / expPartial (n + 1) (z * u) := by
  have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun v : ℝ => collisionLog (n + 1) (z * v) / z ^ (n + 1))
        ((u ^ n / (n.factorial : ℝ)) / expPartial (n + 1) (z * u)) u := by
    have hu' : u ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
    have hu0 : 0 ≤ u := hu'.1
    have he := (expPartial_pos (n + 1) (by omega) (mul_nonneg hz.le hu0)).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    convert (((hasDerivAt_collisionLog_succ n (mul_nonneg hz.le hu0)).comp u
      ((hasDerivAt_id u).const_mul z)).div_const (z ^ (n + 1))) using 1
    simp only [mul_one, mul_pow, pow_succ]
    field_simp [hz.ne', he, hf]
  have hi : IntervalIntegrable
      (fun u : ℝ => (u ^ n / (n.factorial : ℝ)) / expPartial (n + 1) (z * u)) volume 0 1 := by
    have h := (intervalIntegrable_normalizedKernel (n + 1) (by omega) hz.le).div_const
      (n.factorial : ℝ)
    simpa only [Nat.add_sub_cancel, div_right_comm] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simp only [mul_one, mul_zero, collisionLog_at_zero (n + 1) (by omega), zero_div, sub_zero] at h
  rw [← h]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem collisionLog_div_pow_eq_integral (k : ℕ) (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    collisionLog k z / z ^ k =
      1 / ((k - 1).factorial : ℝ) *
        ∫ u : ℝ in 0..1, u ^ (k - 1) / expPartial k (z * u) := by
  cases k with
  | zero => omega
  | succ n => simpa only [Nat.add_sub_cancel] using collisionLog_div_pow_integral_succ n hz

def normalizedCollisionLog (k : ℕ) (z : ℝ) : ℝ :=
  1 / ((k - 1).factorial : ℝ) *
    ∫ u : ℝ in 0..1, u ^ (k - 1) / expPartial k (z * u)

theorem normalizedCollisionLog_eq_div_pow (k : ℕ) (hk : 0 < k) {z : ℝ} (hz : 0 < z) :
    normalizedCollisionLog k z = collisionLog k z / z ^ k :=
  (collisionLog_div_pow_eq_integral k hk hz).symm

theorem normalizedCollisionLog_at_zero (k : ℕ) (hk : 0 < k) :
    normalizedCollisionLog k 0 = 1 / (k.factorial : ℝ) := by
  cases k with
  | zero => omega
  | succ n =>
    simp only [normalizedCollisionLog, Nat.add_sub_cancel, zero_mul,
      expPartial_at_zero (n + 1) (by omega), div_one, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [one_div, ← mul_inv_rev]

theorem measurable_normalizedKernel (k : ℕ) (z : ℝ) :
    Measurable (fun u : ℝ => u ^ (k - 1) / expPartial k (z * u)) :=
  (continuous_id.pow (k - 1)).measurable.div
    ((continuous_expPartial k).comp (continuous_const.mul continuous_id)).measurable

theorem normalizedKernel_norm_le_one (k : ℕ) (hk : 0 < k) {z u : ℝ}
    (hz : 0 ≤ z) (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖u ^ (k - 1) / expPartial k (z * u)‖ ≤ 1 := by
  have hp := pow_nonneg hu.1 (k - 1)
  have hd := one_le_expPartial k hk (mul_nonneg hz hu.1)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (by linarith))]
  exact (div_le_self hp hd).trans (pow_le_one₀ hu.1 hu.2)

theorem continuousOn_normalizedCollisionLog (k : ℕ) (hk : 0 < k) :
    ContinuousOn (normalizedCollisionLog k) (Ici 0) := by
  intro z hz
  apply continuousWithinAt_const.mul
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => (1 : ℝ))
  · exact Filter.Eventually.of_forall (fun x =>
      (measurable_normalizedKernel k x).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine ae_of_all _ (fun u hu => ?_)
    have hu' : u ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
    exact normalizedKernel_norm_le_one k hk hx ⟨hu'.1.le, hu'.2⟩
  · exact intervalIntegrable_const
  · refine ae_of_all _ (fun u hu => ?_)
    have hu' : u ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
    exact (continuousAt_const.div
        (((continuous_expPartial k).comp (continuous_id.mul continuous_const)).continuousAt)
        (expPartial_pos k hk (mul_nonneg hz hu'.1.le)).ne').continuousWithinAt

theorem antitoneOn_normalizedCollisionLog (k : ℕ) (hk : 0 < k) :
    AntitoneOn (normalizedCollisionLog k) (Ici 0) := by
  intro x hx y hy hxy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_normalizedKernel k hk hy) (intervalIntegrable_normalizedKernel k hk hx)
  intro u hu
  apply div_le_div_of_nonneg_left (pow_nonneg hu.1 _) (expPartial_pos k hk (mul_nonneg hx hu.1))
  exact expPartial_mono k (mul_nonneg hx hu.1) (mul_nonneg hy hu.1)
    (mul_le_mul_of_nonneg_right hxy hu.1)

theorem normalizedCollisionLog_le_factorial_inv (k : ℕ) (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    normalizedCollisionLog k z ≤ 1 / (k.factorial : ℝ) := by
  rw [← normalizedCollisionLog_at_zero k hk]
  exact antitoneOn_normalizedCollisionLog k hk (by simp) hz hz

theorem normalizedCollisionLog_nonneg (k : ℕ) (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ normalizedCollisionLog k z := by
  by_cases hz0 : z = 0
  · rw [hz0, normalizedCollisionLog_at_zero k hk]
    positivity
  · rw [normalizedCollisionLog_eq_div_pow k hk (lt_of_le_of_ne hz (Ne.symm hz0))]
    exact div_nonneg (collisionLog_nonneg k hk hz) (pow_nonneg hz k)

theorem expPartial_strictMonoOn (k : ℕ) (hk : 2 ≤ k) :
    StrictMonoOn (expPartial k) (Ici 0) := by
  intro x hx y _ hxy
  apply Finset.sum_lt_sum
  · intro r _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy.le r) (by positivity)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simpa using hxy

theorem strictAntiOn_normalizedCollisionLog (k : ℕ) (hk : 2 ≤ k) :
    StrictAntiOn (normalizedCollisionLog k) (Ici 0) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (continuousOn_normalizedKernel k (by omega) hy)
      (continuousOn_normalizedKernel k (by omega) hx)
  · intro u hu
    apply div_le_div_of_nonneg_left (pow_nonneg hu.1.le _)
      (expPartial_pos k (by omega) (mul_nonneg hx hu.1.le))
    exact expPartial_mono k (mul_nonneg hx hu.1.le) (mul_nonneg hy hu.1.le)
      (mul_le_mul_of_nonneg_right hxy.le hu.1.le)
  · refine ⟨1, by norm_num, ?_⟩
    simp only [one_pow, mul_one]
    exact one_div_lt_one_div_of_lt (expPartial_pos k (by omega) hx)
      (expPartial_strictMonoOn k hk hx hy hxy)

theorem tendsto_collisionLog_div_pow_zero (k : ℕ) (hk : 0 < k) :
    Tendsto (fun z : ℝ => collisionLog k z / z ^ k) (𝓝[>] 0)
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have hc := (continuousOn_normalizedCollisionLog k hk 0 (by simp)).mono Ioi_subset_Ici_self
  change Tendsto (normalizedCollisionLog k) (𝓝[>] 0) (𝓝 (normalizedCollisionLog k 0)) at hc
  rw [normalizedCollisionLog_at_zero k hk] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact normalizedCollisionLog_eq_div_pow k hk hz

end ProbabilityPowering

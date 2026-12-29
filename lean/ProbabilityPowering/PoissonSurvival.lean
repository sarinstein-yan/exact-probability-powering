import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Truncated exponential and collision survival inequalities

The analytic functions in the Poissonized collision proof are defined on real
arguments. Every order or logarithm assertion uses nonnegative arguments and
a positive threshold. Probabilistic clock construction is treated separately.
-/

noncomputable section

namespace ProbabilityPowering

open Finset Set

def expPartial (k : ℕ) (x : ℝ) : ℝ := ∑ r ∈ range k, x ^ r / (r.factorial : ℝ)

def collisionPhi (k : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * expPartial k x

def collisionLog (k : ℕ) (x : ℝ) : ℝ := x - Real.log (expPartial k x)

@[simp] theorem expPartial_zero (x : ℝ) : expPartial 0 x = 0 := by simp [expPartial]

theorem expPartial_succ (k : ℕ) (x : ℝ) :
    expPartial (k + 1) x = expPartial k x + x ^ k / (k.factorial : ℝ) := by
  simp [expPartial, sum_range_succ]

@[simp] theorem expPartial_one (x : ℝ) : expPartial 1 x = 1 := by simp [expPartial]

theorem expPartial_at_zero (k : ℕ) (hk : 0 < k) : expPartial k 0 = 1 := by
  cases k with
  | zero => omega
  | succ n => simp [expPartial, sum_range_succ']

theorem expPartial_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ expPartial k x := by
  exact sum_nonneg (fun r _ => div_nonneg (pow_nonneg hx r) (by positivity))

theorem one_le_expPartial (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ expPartial k x := by
  have h := single_le_sum (f := fun r => x ^ r / (r.factorial : ℝ))
    (fun r (_ : r ∈ range k) => div_nonneg (pow_nonneg hx r) (by positivity))
    (show 0 ∈ range k by simpa)
  simpa [expPartial] using h

theorem expPartial_pos (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 < expPartial k x := lt_of_lt_of_le zero_lt_one (one_le_expPartial k hk hx)

theorem expPartial_mono (k : ℕ) : MonotoneOn (expPartial k) (Ici 0) := by
  intro x hx y _ hxy
  exact sum_le_sum (fun r _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hx hxy r) (by positivity))

theorem expPartial_le_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    expPartial k x ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx k

theorem collisionPhi_pos (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 < collisionPhi k x := mul_pos (Real.exp_pos _) (expPartial_pos k hk hx)

theorem collisionPhi_le_one (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : collisionPhi k x ≤ 1 := by
  calc
    collisionPhi k x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_left (expPartial_le_exp k hx) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem collisionLog_eq_neg_log (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    collisionLog k x = -Real.log (collisionPhi k x) := by
  rw [collisionLog, collisionPhi, Real.log_mul (Real.exp_ne_zero _)
    (expPartial_pos k hk hx).ne', Real.log_exp]
  ring

theorem collisionPhi_eq_exp_neg_log (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    collisionPhi k x = Real.exp (-collisionLog k x) := by
  rw [collisionLog_eq_neg_log k hk hx, neg_neg, Real.exp_log (collisionPhi_pos k hk hx)]

theorem collisionLog_nonneg (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ collisionLog k x := by
  rw [collisionLog_eq_neg_log k hk hx]
  exact neg_nonneg.mpr (Real.log_nonpos (collisionPhi_pos k hk hx).le (collisionPhi_le_one k hx))

theorem collisionLog_at_zero (k : ℕ) (hk : 0 < k) : collisionLog k 0 = 0 := by
  simp [collisionLog, expPartial_at_zero k hk]

theorem hasDerivAt_expTerm_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n + 1).factorial : ℝ))
      (x ^ n / (n.factorial : ℝ)) x := by
  convert ((hasDerivAt_id x).pow (n + 1)).div_const ((n + 1).factorial : ℝ) using 1
  simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, id_eq]
  field_simp

theorem hasDerivAt_expPartial_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (expPartial (n + 1)) (expPartial n x) x := by
  induction n with
  | zero =>
    rw [show expPartial (0 + 1) = (fun _ : ℝ => 1) from funext expPartial_one, expPartial_zero]
    exact hasDerivAt_const x 1
  | succ n ih =>
    convert ih.add (hasDerivAt_expTerm_succ n x) using 1
    · ext z
      exact expPartial_succ (n + 1) z
    · exact expPartial_succ n x

theorem continuous_expPartial (k : ℕ) : Continuous (expPartial k) := by
  cases k with
  | zero => simpa only [expPartial_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | succ n => exact continuous_iff_continuousAt.mpr (fun x =>
      (hasDerivAt_expPartial_succ n x).continuousAt)

theorem hasDerivAt_collisionLog_succ (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (collisionLog (n + 1))
      ((x ^ n / (n.factorial : ℝ)) / expPartial (n + 1) x) x := by
  have he := (expPartial_pos (n + 1) (by omega) hx).ne'
  convert (hasDerivAt_id x).sub ((hasDerivAt_expPartial_succ n x).log he) using 1
  · calc
      (x ^ n / (n.factorial : ℝ)) / expPartial (n + 1) x =
          (expPartial (n + 1) x - expPartial n x) / expPartial (n + 1) x := by
        congr 1
        rw [expPartial_succ]
        ring
      _ = 1 - expPartial n x / expPartial (n + 1) x := by rw [sub_div, div_self he]

theorem monotoneOn_nonneg_of_hasDerivAt {f f' : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hn : ∀ x, 0 ≤ x → 0 ≤ f' x) : MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => hn x (interior_subset hx)

theorem collisionLog_le_power (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    collisionLog k x ≤ x ^ k / (k.factorial : ℝ) := by
  cases k with
  | zero => omega
  | succ n =>
    have hm := monotoneOn_nonneg_of_hasDerivAt
      (fun z hz => (hasDerivAt_expTerm_succ n z).sub (hasDerivAt_collisionLog_succ n hz))
      (fun z hz => sub_nonneg.mpr (div_le_self
        (div_nonneg (pow_nonneg hz n) (by positivity)) (one_le_expPartial (n + 1) (by omega) hz)))
    have h := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
    change (0 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) - collisionLog (n + 1) 0 ≤
      x ^ (n + 1) / ((n + 1).factorial : ℝ) - collisionLog (n + 1) x at h
    simp only [zero_pow (Nat.succ_ne_zero n), zero_div,
      collisionLog_at_zero (n + 1) (by omega), sub_self] at h
    exact sub_nonneg.mp h

theorem collisionLog_scale (k : ℕ) (hk : 0 < k) {c x : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    c ^ k * collisionLog k x ≤ collisionLog k (c * x) := by
  cases k with
  | zero => omega
  | succ n =>
    let d : ℝ → ℝ := fun z => c ^ (n + 1) * (z ^ n / (n.factorial : ℝ)) *
      ((expPartial (n + 1) (c * z))⁻¹ - (expPartial (n + 1) z)⁻¹)
    have hd (z : ℝ) (hz : 0 ≤ z) :
        HasDerivAt (fun u => collisionLog (n + 1) (c * u) -
          c ^ (n + 1) * collisionLog (n + 1) u) (d z) z := by
      convert ((hasDerivAt_collisionLog_succ n (mul_nonneg hc hz)).comp z
        ((hasDerivAt_id z).const_mul c)).sub
        ((hasDerivAt_collisionLog_succ n hz).const_mul (c ^ (n + 1))) using 1
      simp only [d, mul_one, mul_pow, pow_succ, div_eq_mul_inv]
      ring
    have hn (z : ℝ) (hz : 0 ≤ z) : 0 ≤ d z := by
      have he : expPartial (n + 1) (c * z) ≤ expPartial (n + 1) z :=
        expPartial_mono (n + 1) (mul_nonneg hc hz) hz (mul_le_of_le_one_left hz hc1)
      have hi := inv_anti₀ (expPartial_pos (n + 1) (by omega) (mul_nonneg hc hz)) he
      exact mul_nonneg (mul_nonneg (pow_nonneg hc _) (div_nonneg (pow_nonneg hz _) (by positivity)))
        (sub_nonneg.mpr hi)
    have h := (monotoneOn_nonneg_of_hasDerivAt hd hn)
      (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
    simp only [mul_zero, collisionLog_at_zero (n + 1) (by omega), sub_self] at h
    exact sub_nonneg.mp h

theorem collisionLog_div_pow_antitone (k : ℕ) (hk : 0 < k) :
    AntitoneOn (fun x : ℝ => collisionLog k x / x ^ k) (Ioi 0) := by
  intro x hx y hy hxy
  have h := collisionLog_scale k hk (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy) hy.le
  rw [div_mul_cancel₀ _ hy.ne'] at h
  apply (div_le_div_iff₀ (pow_pos hy k) (pow_pos hx k)).mpr
  have h' := (div_le_iff₀ (pow_pos hy k)).mp (by
    simpa only [div_pow, div_mul_eq_mul_div] using h)
  nlinarith

end ProbabilityPowering

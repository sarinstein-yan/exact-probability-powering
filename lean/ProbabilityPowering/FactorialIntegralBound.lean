import ProbabilityPowering.PoissonSurvival
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

/-! # The elementary factorial upper bound used in joint growth -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped Classical

theorem log_factorial_sum_range (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ i ∈ Finset.range n, Real.log ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Finset.sum_range_succ, ih]
    push_cast
    ring

theorem log_factorial_le_log_integral (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ ∫ x : ℝ in 1..1 + (n : ℝ), Real.log x := by
  have hm : MonotoneOn Real.log (Icc (1 : ℝ) (1 + (n : ℝ))) := by
    intro x hx y _ hxy
    exact Real.log_le_log (by linarith [hx.1]) hxy
  have h := hm.sum_le_integral (a := n)
  rw [log_factorial_sum_range]
  simpa only [add_comm (1 : ℝ)] using h

theorem log_factorial_upper_bound (k : ℕ) (hk : 0 < k) :
    Real.log (k.factorial : ℝ) ≤
      (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1 + Real.log (k : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := log_factorial_le_log_integral n
  rw [integral_log] at h
  simp only [Real.log_one, mul_zero, sub_zero] at h
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  push_cast
  have he : (1 : ℝ) + n = (n : ℝ) + 1 := by ring
  rw [he] at h
  linarith

theorem factorial_elementary_upper_bound (k : ℕ) (hk : 0 < k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.exp_le_exp.mpr (log_factorial_upper_bound k hk)
  rw [Real.exp_log (by positivity : (0 : ℝ) < k.factorial)] at h
  convert h using 1
  rw [show (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1 + Real.log (k : ℝ) =
      1 + Real.log (k : ℝ) + (k : ℝ) * (Real.log (k : ℝ) - 1) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hkR, Real.exp_nat_mul,
    Real.exp_sub, Real.exp_log hkR]

end ProbabilityPowering

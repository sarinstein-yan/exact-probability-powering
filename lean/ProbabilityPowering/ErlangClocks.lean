import ProbabilityPowering.ExponentialClocks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

/-! # The law of finite sums of exponential interarrival times -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Shape n+1 and rate one, with the density zero on negative arguments. -/
def erlangDensity (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (Real.exp (-x) * x ^ n / (n.factorial : ℝ)) else 0

theorem erlangDensity_eq_gamma (n : ℕ) : erlangDensity n = gammaPDF ((n : ℝ) + 1) 1 := by
  funext x
  unfold erlangDensity gammaPDF gammaPDFReal
  simp only [Real.one_rpow, Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
    Real.rpow_natCast, one_mul]
  split_ifs
  · congr 1
    ring
  · simp

theorem measurable_erlangDensity (n : ℕ) : Measurable (erlangDensity n) := by
  rw [erlangDensity_eq_gamma]
  exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)

def erlangMeasure (n : ℕ) : Measure ℝ := volume.withDensity (erlangDensity n)

theorem erlangMeasure_eq_gamma (n : ℕ) : erlangMeasure n = gammaMeasure ((n : ℝ) + 1) 1 := by
  rw [erlangMeasure, erlangDensity_eq_gamma]
  rfl

instance (n : ℕ) : IsProbabilityMeasure (erlangMeasure n) := by
  rw [erlangMeasure_eq_gamma]
  exact isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one

@[simp] theorem erlangMeasure_zero : erlangMeasure 0 = expMeasure 1 := by
  simp only [erlangMeasure_eq_gamma, Nat.cast_zero, zero_add]
  rfl

theorem erlangDensity_product (n : ℕ) (x y : ℝ) :
    erlangDensity n y * erlangDensity 0 (-y + x) =
      (Icc (0 : ℝ) x).indicator
        (fun u => ENNReal.ofReal ((Real.exp (-x) / (n.factorial : ℝ)) * u ^ n)) y := by
  by_cases hy : 0 ≤ y
  · by_cases hyx : y ≤ x
    · have hxy : 0 ≤ -y + x := by linarith
      rw [indicator_of_mem (show y ∈ Icc (0 : ℝ) x from ⟨hy, hyx⟩)]
      simp only [erlangDensity, if_pos hy, if_pos hxy, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-y) * y ^ n / (n.factorial : ℝ))]
      congr 1
      calc
        Real.exp (-y) * y ^ n / (n.factorial : ℝ) * Real.exp (-(-y + x)) =
            (Real.exp (-y) * Real.exp (-(-y + x))) * (y ^ n / (n.factorial : ℝ)) := by ring
        _ = Real.exp (-x) * (y ^ n / (n.factorial : ℝ)) := by
          rw [← Real.exp_add]
          congr 2
          ring
        _ = (Real.exp (-x) / (n.factorial : ℝ)) * y ^ n := by ring
    · have hxy : ¬ 0 ≤ -y + x := by linarith
      have hout : y ∉ Icc (0 : ℝ) x := fun h => hyx h.2
      simp [erlangDensity, hxy, indicator_of_notMem hout]
  · simp [erlangDensity, hy]

theorem integral_Icc_pow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y : ℝ in Icc 0 x, y ^ n) = x ^ (n + 1) / ((n : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx, integral_pow]
  simp

theorem erlangDensity_convolution (n : ℕ) :
    lconvolution (erlangDensity n) (erlangDensity 0) volume = erlangDensity (n + 1) := by
  funext x
  simp only [lconvolution_def, erlangDensity_product]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · have hi : IntegrableOn (fun y : ℝ => (Real.exp (-x) / (n.factorial : ℝ)) * y ^ n) (Icc 0 x) :=
      (by fun_prop : Continuous (fun y : ℝ => (Real.exp (-x) / (n.factorial : ℝ)) * y ^ n)).continuousOn.integrableOn_Icc
    have hp : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) x)]
        (fun y : ℝ => (Real.exp (-x) / (n.factorial : ℝ)) * y ^ n) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg (by positivity) (pow_nonneg hy.1 n)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hp, integral_const_mul, integral_Icc_pow n hx,
      erlangDensity, if_pos hx]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  · simp [erlangDensity, hx]

theorem erlangMeasure_conv_unitExp (n : ℕ) :
    Measure.conv (erlangMeasure n) (expMeasure 1) = erlangMeasure (n + 1) := by
  rw [← erlangMeasure_zero, erlangMeasure, erlangMeasure,
    conv_withDensity_eq_lconvolution (measurable_erlangDensity n) (measurable_erlangDensity 0),
    erlangDensity_convolution]
  rfl

theorem clockPrefix_indep_next (n : ℕ) :
    IndepFun (fun ξ => clockPrefix ξ n) (fun ξ : ℕ → ℝ => ξ n) exponentialClocks := by
  have h := exponentialClocks_independent.indepFun_sum_range_succ (fun r => measurable_pi_apply r) n
  have he : (∑ j ∈ Finset.range n, fun ξ : ℕ → ℝ => ξ j) = (fun ξ => clockPrefix ξ n) := by
    funext ξ
    simp [clockPrefix]
  rw [he] at h
  exact h

theorem clockPrefix_erlang_law (n : ℕ) :
    exponentialClocks.map (fun ξ => clockPrefix ξ (n + 1)) = erlangMeasure n := by
  induction n with
  | zero =>
    rw [erlangMeasure_zero]
    convert exponentialClocks_eval 0 using 1
    congr 1
    funext ξ
    simp [clockPrefix]
  | succ n ih =>
    have he : (fun ξ => clockPrefix ξ (n + 1 + 1)) =
        (fun ξ => clockPrefix ξ (n + 1)) + (fun ξ : ℕ → ℝ => ξ (n + 1)) :=
      funext (fun ξ => clockPrefix_succ ξ (n + 1))
    rw [he, (clockPrefix_indep_next (n + 1)).map_add_eq_map_conv_map
      (measurable_clockPrefix (n + 1)) (measurable_pi_apply (n + 1)),
      ih, exponentialClocks_eval, erlangMeasure_conv_unitExp]

end ProbabilityPowering

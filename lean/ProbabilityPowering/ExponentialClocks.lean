import ProbabilityPowering.PoissonIntegrals
import Mathlib.Probability.Distributions.Exponential
import ProbabilityPowering.SampleStream

set_option autoImplicit false

/-! # Independent rate-one exponential interarrival clocks -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

instance unitExp_isProbability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

theorem lintegral_unitExp : (∫⁻ x : ℝ, ENNReal.ofReal x ∂expMeasure 1) = 1 := by
  have hm : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  rw [expMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hm ENNReal.measurable_ofReal]
  have he : (exponentialPDF 1 * ENNReal.ofReal) =
      (Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (x * Real.exp (-x))) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      simp only [Pi.mul_apply, exponentialPDF_of_nonneg hx.le, one_mul, ENNReal.ofReal_mul hx.le]
      exact mul_comm _ _
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      simp only [Pi.mul_apply, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hx), mul_zero]
  rw [he, lintegral_indicator measurableSet_Ioi]
  have hi : IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi 0) := by
    simpa [mul_comm] using integrableOn_poissonTerm 1 (a := 1) zero_lt_one
  have hv : (∫ x : ℝ in Ioi 0, x * Real.exp (-x)) = 1 := by
    simpa using integral_pow_mul_exp 1 (a := 1) zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal hi, hv, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg hx.le (Real.exp_pos _).le

theorem unitExp_ae_pos : ∀ᵐ x : ℝ ∂expMeasure 1, 0 < x := by
  have hz : expMeasure 1 (Iic (0 : ℝ)) = 0 := by
    rw [expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic]
    simpa using lintegral_exponentialPDF_eq_antiDeriv (r := 1) zero_lt_one (0 : ℝ)
  apply ae_iff.mpr
  simpa only [not_lt] using hz

def exponentialClocks : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure 1)

instance : IsProbabilityMeasure exponentialClocks :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => expMeasure 1)))

theorem exponentialClocks_eval (n : ℕ) :
    exponentialClocks.map (fun ξ => ξ n) = expMeasure 1 :=
  Measure.infinitePi_map_eval _ n

theorem exponentialClocks_independent :
    iIndepFun (fun n (ξ : ℕ → ℝ) => ξ n) exponentialClocks :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

theorem exponentialClocks_ae_pos : ∀ᵐ ξ ∂exponentialClocks, ∀ n, 0 < ξ n := by
  apply ae_all_iff.mpr
  intro n
  have h : ∀ᵐ x ∂exponentialClocks.map (fun ξ => ξ n), 0 < x := by
    rw [exponentialClocks_eval]
    exact unitExp_ae_pos
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h

theorem exponentialClocks_lintegral_coordinate (n : ℕ) :
    (∫⁻ ξ, ENNReal.ofReal (ξ n) ∂exponentialClocks) = 1 := by
  rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply n),
    exponentialClocks_eval, lintegral_unitExp]

def clockPrefix (ξ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ r ∈ Finset.range n, ξ r

@[simp] theorem clockPrefix_zero (ξ : ℕ → ℝ) : clockPrefix ξ 0 = 0 := by simp [clockPrefix]

theorem clockPrefix_succ (ξ : ℕ → ℝ) (n : ℕ) :
    clockPrefix ξ (n + 1) = clockPrefix ξ n + ξ n := by simp [clockPrefix, Finset.sum_range_succ]

theorem clockPrefix_nonneg {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) (n : ℕ) : 0 ≤ clockPrefix ξ n :=
  Finset.sum_nonneg (fun r _ => hξ r)

theorem clockPrefix_strictMono {ξ : ℕ → ℝ} (hξ : ∀ n, 0 < ξ n) : StrictMono (clockPrefix ξ) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [clockPrefix_succ]
  exact lt_add_of_pos_right _ (hξ n)

theorem measurable_clockPrefix (n : ℕ) : Measurable (fun ξ => clockPrefix ξ n) := by
  exact Finset.measurable_sum _ (fun r _ => measurable_pi_apply r)

end ProbabilityPowering

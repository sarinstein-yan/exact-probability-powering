import ProbabilityPowering.GammaNatLaplace
import ProbabilityPowering.ExponentialSimplexReconstruction
import Mathlib.Probability.Moments.Basic

set_option autoImplicit false

/-! # Lower-tail Chernoff bounds for the actual integer-shape Gamma law -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def gammaRateFunction (u : ℝ) : ℝ := u - 1 - Real.log u

theorem integrable_gamma_nat_laplace (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun r => Real.exp (-(a * r))) (gammaMeasure ((n : ℝ) + 1) 1) := by
  letI := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1)
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [gamma_nat_positive n] with r hr
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hr.le))

theorem integral_gamma_nat_laplace (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∫ r, Real.exp (-(a * r)) ∂gammaMeasure ((n : ℝ) + 1) 1) =
      (1 / (1 + a)) ^ (n + 1) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => (Real.exp_pos _).le))
    (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_gamma_nat_laplace n a ha)
    (Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  exact lintegral_gamma_nat_laplace n a ha

theorem gamma_nat_lower_tail_laplace (n : ℕ) (t a : ℝ) (ha : 0 ≤ a) :
    (gammaMeasure ((n : ℝ) + 1) 1).real (Iic t) ≤
      Real.exp (a * t) * (1 / (1 + a)) ^ (n + 1) := by
  letI := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 1)
  have h := measure_le_le_exp_mul_mgf (X := id) (μ := gammaMeasure ((n : ℝ) + 1) 1)
    t (t := -a) (neg_nonpos.mpr ha) (by
      simpa only [id_eq, neg_mul] using integrable_gamma_nat_laplace n a ha)
  simpa only [mgf, id_eq, neg_neg, neg_mul, integral_gamma_nat_laplace n a ha] using h

theorem gamma_nat_lower_tail_chernoff (n : ℕ) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    (gammaMeasure ((n : ℝ) + 1) 1).real (Iic (u * ((n : ℝ) + 1))) ≤
      Real.exp (-((n : ℝ) + 1) * gammaRateFunction u) := by
  have ha : 0 ≤ 1 / u - 1 := sub_nonneg.mpr ((le_div_iff₀ hu).mpr (by simpa))
  have h := gamma_nat_lower_tail_laplace n (u * ((n : ℝ) + 1)) (1 / u - 1) ha
  have hb : 1 / (1 + (1 / u - 1)) = u := by
    field_simp
    ring
  have he : (1 / u - 1) * (u * ((n : ℝ) + 1)) = (1 - u) * ((n : ℝ) + 1) := by
    field_simp
  have hp : u ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log u) := by
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log hu]
  rw [hb, he, hp, ← Real.exp_add] at h
  convert h using 1
  congr 1
  unfold gammaRateFunction
  ring

theorem gamma_lower_tail_chernoff (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    (gammaMeasure (k : ℝ) 1).real (Iic (u * (k : ℝ))) ≤
      Real.exp (-(k : ℝ) * gammaRateFunction u) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [Nat.cast_succ] using gamma_nat_lower_tail_chernoff n u hu hu1

theorem gamma_lower_tail_three_quarters (k : ℕ) (hk : 0 < k) :
    (gammaMeasure (k : ℝ) 1).real (Iic ((3 / 4 : ℝ) * k)) ≤
      Real.exp (-(k : ℝ) * gammaRateFunction (3 / 4)) :=
  gamma_lower_tail_chernoff k hk (3 / 4) (by norm_num) (by norm_num)

end ProbabilityPowering

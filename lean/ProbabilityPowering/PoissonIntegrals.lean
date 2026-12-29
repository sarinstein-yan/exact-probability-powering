import ProbabilityPowering.PoissonCounts
import Mathlib.MeasureTheory.Integral.Gamma

set_option autoImplicit false

/-! # Integrals of the lower and upper collision-survival envelopes -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal NNReal

theorem integral_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-(a * t))) =
      (1 / a) ^ (n + 1) * (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have he : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [he, Real.rpow_natCast] at h
  exact h

theorem integral_poissonTerm (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(a * t)) * (a * t) ^ n / (n.factorial : ℝ)) = 1 / a := by
  have he : (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ n / (n.factorial : ℝ)) =
      (fun t => (a ^ n / (n.factorial : ℝ)) * (t ^ n * Real.exp (-(a * t)))) := by
    funext t
    rw [mul_pow]
    ring
  rw [he, integral_const_mul, integral_pow_mul_exp n ha, one_div_pow, pow_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem integrableOn_poissonTerm (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * (a * t) ^ n / (n.factorial : ℝ))
      (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_poissonTerm n ha] at hz
  exact (one_div_ne_zero ha.ne') hz

theorem collisionPhi_eq_sum (k : ℕ) (x : ℝ) :
    collisionPhi k x = ∑ n ∈ Finset.range k, Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by
  simp [collisionPhi, expPartial, Finset.mul_sum, mul_div_assoc]

theorem integrableOn_collisionPhi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => collisionPhi k (a * t)) (Ioi 0) := by
  simp_rw [collisionPhi_eq_sum]
  exact integrable_finset_sum _ (fun n _ => integrableOn_poissonTerm n ha)

theorem integral_collisionPhi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, collisionPhi k (a * t)) = (k : ℝ) / a := by
  simp_rw [collisionPhi_eq_sum]
  rw [integral_finset_sum _ (fun n _ => integrableOn_poissonTerm n ha)]
  simp only [integral_poissonTerm _ ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem lintegral_collisionPhi (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (collisionPhi k (a * t))) = ENNReal.ofReal ((k : ℝ) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_collisionPhi k ha), integral_collisionPhi k ha]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.exp_pos _).le (expPartial_nonneg k (mul_nonneg ha.le ht.le))

theorem integral_collisionLower (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Ioi 0, Real.exp (-((a * t) ^ k / (k.factorial : ℝ)))) =
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) / a := by
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : (fun t : ℝ => Real.exp (-(t ^ k / (k.factorial : ℝ)))) =
      (fun t => Real.exp (-(1 / (k.factorial : ℝ)) * t ^ (k : ℝ))) := by
    funext t
    rw [Real.rpow_natCast]
    congr 1
    ring
  rw [integral_comp_mul_left_Ioi (fun t : ℝ => Real.exp (-(t ^ k / (k.factorial : ℝ)))) 0 ha,
    mul_zero, smul_eq_mul, he, integral_exp_neg_mul_rpow hk' (one_div_pos.mpr hf)]
  have hp : (1 / (k.factorial : ℝ)) ^ (-1 / (k : ℝ)) =
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hf.le]
    congr 1
    ring
  rw [hp]
  simp only [add_comm (1 / (k : ℝ)) 1]
  ring

theorem integrableOn_collisionLower (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-((a * t) ^ k / (k.factorial : ℝ)))) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_collisionLower k hk ha] at hz
  have hp : 0 < (k.factorial : ℝ) ^ (1 / (k : ℝ)) *
      Real.Gamma (1 + 1 / (k : ℝ)) / a := by positivity
  exact hp.ne' hz

theorem lintegral_collisionLower (k : ℕ) (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-((a * t) ^ k / (k.factorial : ℝ))))) =
      ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_collisionLower k hk ha)
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)), integral_collisionLower k hk ha]

theorem poissonCounts_survival_integral_bounds {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (hs : HasSum (fun i => (rate i : ℝ) ^ k) (a ^ k)) :
    ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) / a) ≤
      (∫⁻ t : ℝ in Ioi 0, poissonCountsLaw rate t.toNNReal (poissonNoCollision k)) ∧
    (∫⁻ t : ℝ in Ioi 0, poissonCountsLaw rate t.toNNReal (poissonNoCollision k)) ≤
      ENNReal.ofReal ((k : ℝ) / a) := by
  constructor
  · rw [← lintegral_collisionLower k hk ha]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (0 : ℝ) < t at ht
    simpa only [Real.coe_toNNReal' t, max_eq_left ht.le] using
      (poissonCounts_noCollision_bounds rate t.toNNReal hk ha hs).1
  · rw [← lintegral_collisionPhi k ha]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (0 : ℝ) < t at ht
    simpa only [Real.coe_toNNReal' t, max_eq_left ht.le] using
      (poissonCounts_noCollision_bounds rate t.toNNReal hk ha hs).2

end ProbabilityPowering

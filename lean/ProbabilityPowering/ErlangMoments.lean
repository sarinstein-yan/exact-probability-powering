import ProbabilityPowering.ErlangClocks

set_option autoImplicit false

/-! # Moments of the actual independent exponential clock prefixes -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem erlangMeasure_ae_nonneg (n : ℕ) : ∀ᵐ x : ℝ ∂erlangMeasure n, 0 ≤ x := by
  rw [← clockPrefix_erlang_law n]
  apply (ae_map_iff (measurable_clockPrefix (n + 1)).aemeasurable
    (measurableSet_le measurable_const measurable_id)).mpr
  filter_upwards [exponentialClocks_ae_pos] with ξ hξ
  exact clockPrefix_nonneg (fun r => (hξ r).le) _

theorem integrableOn_unitExp_power_kernel (r : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ r * Real.exp (-x)) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  have hv : (∫ x : ℝ in Ioi 0, x ^ r * Real.exp (-x)) = (r.factorial : ℝ) := by
    simpa using integral_pow_mul_exp r (a := 1) (by norm_num)
  rw [hv] at hz
  exact (show (r.factorial : ℝ) ≠ 0 by positivity) hz

theorem erlangMeasure_lintegral_pow (n r : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ r) ∂erlangMeasure n) =
      ENNReal.ofReal (((n + r).factorial : ℝ) / (n.factorial : ℝ)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const r)
  rw [erlangMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_erlangDensity n) hm]
  have he : (erlangDensity n * (fun x : ℝ => ENNReal.ofReal (x ^ r))) =
      (Ici (0 : ℝ)).indicator
        (fun x => ENNReal.ofReal (x ^ (n + r) * Real.exp (-x) / (n.factorial : ℝ))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
      simp only [Pi.mul_apply, erlangDensity, if_pos hx]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-x) * x ^ n / (n.factorial : ℝ))]
      congr 1
      rw [pow_add]
      ring
    · simp [erlangDensity, hx]
  rw [he, lintegral_indicator measurableSet_Ici]
  have hi : IntegrableOn
      (fun x : ℝ => x ^ (n + r) * Real.exp (-x) / (n.factorial : ℝ)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_unitExp_power_kernel (n + r)).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · simp_rw [div_eq_mul_inv]
    rw [integral_Ici_eq_integral_Ioi, integral_mul_const]
    congr 2
    simpa using integral_pow_mul_exp (n + r) (a := 1) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact div_nonneg (mul_nonneg (pow_nonneg (show 0 ≤ x from hx) (n + r)) (Real.exp_pos _).le)
      (Nat.cast_nonneg _)

theorem erlangMeasure_integral_pow (n r : ℕ) :
    (∫ x : ℝ, x ^ r ∂erlangMeasure n) = ((n + r).factorial : ℝ) / (n.factorial : ℝ) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const r)
  have h := integral_toReal (μ := erlangMeasure n) hm.aemeasurable
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
  rw [erlangMeasure_lintegral_pow, ENNReal.toReal_ofReal (by positivity)] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [erlangMeasure_ae_nonneg n] with x hx
  exact (ENNReal.toReal_ofReal (pow_nonneg hx r)).symm

theorem integrable_erlangMeasure_pow (n r : ℕ) :
    Integrable (fun x : ℝ => x ^ r) (erlangMeasure n) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const r)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (show (∫⁻ x : ℝ, ENNReal.ofReal (x ^ r) ∂erlangMeasure n) ≠ ⊤ by
      rw [erlangMeasure_lintegral_pow]; exact ENNReal.ofReal_ne_top)
  apply hi.congr
  filter_upwards [erlangMeasure_ae_nonneg n] with x hx
  exact ENNReal.toReal_ofReal (pow_nonneg hx r)

end ProbabilityPowering

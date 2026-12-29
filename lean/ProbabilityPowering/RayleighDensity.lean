import ProbabilityPowering.UniformRayleighLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

/-! # The density of the existing Rayleigh probability measure -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

def rayleighDensity (x : ℝ) : ℝ := x * Real.exp (-(x ^ 2 / 2))

theorem continuous_rayleighDensity : Continuous rayleighDensity := by
  unfold rayleighDensity
  fun_prop

theorem rayleighDensity_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rayleighDensity x :=
  mul_nonneg hx (Real.exp_pos _).le

theorem hasDerivAt_neg_rayleighSurvival (x : ℝ) :
    HasDerivAt (fun u : ℝ => -Real.exp (-(u ^ 2 / 2))) (rayleighDensity x) x := by
  convert ((((hasDerivAt_id x).pow 2).div_const 2).neg.exp.neg) using 1
  simp [rayleighDensity]
  ring

theorem tendsto_neg_rayleighSurvival :
    Tendsto (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_div_const (by norm_num)
  simpa only [neg_zero] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).neg

theorem integrableOn_rayleighDensity {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn rayleighDensity (Ioi t) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_neg_rayleighSurvival x)
    (fun _ hx => rayleighDensity_nonneg (ht.trans hx.le)) tendsto_neg_rayleighSurvival

theorem integral_rayleighDensity_tail {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : ℝ in Ioi t, rayleighDensity x) = Real.exp (-(t ^ 2 / 2)) := by
  simpa only [zero_sub, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hasDerivAt_neg_rayleighSurvival x)
      (fun x hx => rayleighDensity_nonneg (ht.trans hx.le)) tendsto_neg_rayleighSurvival

theorem lintegral_rayleighDensity_tail {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ x : ℝ in Ioi t, ENNReal.ofReal (rayleighDensity x)) =
      ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rayleighDensity ht),
    integral_rayleighDensity_tail ht]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact rayleighDensity_nonneg (ht.trans hx.le)

def rayleighDensityMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (rayleighDensity x))

theorem rayleighDensityMeasure_univ : rayleighDensityMeasure univ = 1 := by
  rw [rayleighDensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_rayleighDensity_tail (le_refl 0)]
  norm_num

instance rayleighDensityMeasure_isProbability : IsProbabilityMeasure rayleighDensityMeasure :=
  ⟨rayleighDensityMeasure_univ⟩

theorem rayleighDensityMeasure_Ioi {t : ℝ} (ht : 0 ≤ t) :
    rayleighDensityMeasure (Ioi t) = ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  rw [rayleighDensityMeasure, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ht,
    lintegral_rayleighDensity_tail ht]

/-- Identification by all survival probabilities, not merely total mass. -/
theorem rayleighLaw_eq_densityMeasure : (rayleighLaw : Measure ℝ) = rayleighDensityMeasure := by
  have htail (t : ℝ) : (rayleighLaw : Measure ℝ) (Ioi t) = rayleighDensityMeasure (Ioi t) := by
    by_cases ht : 0 ≤ t
    · rw [rayleighLaw_Ioi ht, rayleighDensityMeasure_Ioi ht]
    · have ht0 : t ≤ 0 := (lt_of_not_ge ht).le
      have hr0 : (rayleighLaw : Measure ℝ) (Ioi 0) = 1 := by
        rw [rayleighLaw_Ioi (le_refl 0)]; norm_num
      have hd0 : rayleighDensityMeasure (Ioi 0) = 1 := by
        rw [rayleighDensityMeasure_Ioi (le_refl 0)]; norm_num
      have hr : (rayleighLaw : Measure ℝ) (Ioi t) = 1 :=
        le_antisymm prob_le_one (hr0 ▸ measure_mono (Ioi_subset_Ioi ht0))
      have hd : rayleighDensityMeasure (Ioi t) = 1 :=
        le_antisymm prob_le_one (hd0 ▸ measure_mono (Ioi_subset_Ioi ht0))
      rw [hr, hd]
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, htail]

/-- Integration against the existing Rayleigh law is integration against its density. -/
theorem integral_rayleighLaw (f : ℝ → ℝ) :
    (∫ x, f x ∂(rayleighLaw : Measure ℝ)) =
      ∫ x : ℝ in Ioi 0, rayleighDensity x * f x := by
  rw [rayleighLaw_eq_densityMeasure, rayleighDensityMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x => ENNReal.ofReal (rayleighDensity x)) from
        ENNReal.continuous_ofReal.measurable.comp continuous_rayleighDensity.measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (rayleighDensity_nonneg hx.le), smul_eq_mul]

end ProbabilityPowering

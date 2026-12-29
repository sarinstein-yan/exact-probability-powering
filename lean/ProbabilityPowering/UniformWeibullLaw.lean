import ProbabilityPowering.UniformPowerIndexLimit
import ProbabilityPowering.UniformRayleighLaw

set_option autoImplicit false

/-! # Explicit general-power limiting law and weak convergence

The limit is the pushforward of a rate-one exponential by (k! x)^(1/k).
Clipping negative inputs only makes the map globally nonnegative; the
exponential law gives those inputs zero mass.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical

def powerWeibullTransform (k : ℕ) (x : ℝ) : ℝ :=
  ((k.factorial : ℝ) * max x 0) ^ (1 / (k : ℝ))

theorem continuous_powerWeibullTransform (k : ℕ) : Continuous (powerWeibullTransform k) := by
  apply Continuous.rpow_const
  · exact continuous_const.mul (continuous_id.max continuous_const)
  · intro x
    right
    positivity

theorem powerWeibullTransform_nonneg (k : ℕ) (x : ℝ) : 0 ≤ powerWeibullTransform k x :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) _

def powerWeibullLaw (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(expMeasure 1).map (powerWeibullTransform k),
    Measure.isProbabilityMeasure_map (continuous_powerWeibullTransform k).measurable.aemeasurable⟩

theorem powerWeibullTransform_preimage_Ioi (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    powerWeibullTransform k ⁻¹' Ioi t = Ioi (t ^ k / (k.factorial : ℝ)) := by
  ext x
  change t < ((k.factorial : ℝ) * max x 0) ^ (1 / (k : ℝ)) ↔ t ^ k / (k.factorial : ℝ) < x
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [one_div, Real.lt_rpow_inv_iff_of_pos ht (by positivity) hk', Real.rpow_natCast]
  rw [mul_comm (k.factorial : ℝ), ← div_lt_iff₀ hf, lt_max_iff]
  simp only [not_lt_of_ge (div_nonneg (pow_nonneg ht k) hf.le), or_false]

theorem powerWeibullLaw_Ioi (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (powerWeibullLaw k : Measure ℝ) (Ioi t) =
      ENNReal.ofReal (Real.exp (-(t ^ k / (k.factorial : ℝ)))) := by
  change ((expMeasure 1).map (powerWeibullTransform k)) (Ioi t) = _
  rw [Measure.map_apply (continuous_powerWeibullTransform k).measurable measurableSet_Ioi,
    powerWeibullTransform_preimage_Ioi k hk ht, unitExp_Ioi (by positivity)]

theorem powerWeibullLaw_real_Ioi (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (powerWeibullLaw k : Measure ℝ).real (Ioi t) =
      Real.exp (-(t ^ k / (k.factorial : ℝ))) := by
  rw [measureReal_def, powerWeibullLaw_Ioi k hk ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem powerWeibullLaw_real_Ioi_of_nonpos (k : ℕ) (hk : 0 < k) {t : ℝ} (ht : t ≤ 0) :
    (powerWeibullLaw k : Measure ℝ).real (Ioi t) = 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [powerWeibullLaw_real_Ioi k hk (le_refl 0)]
    simp [hk.ne']
  · have he : powerWeibullTransform k ⁻¹' Ioi t = univ := by
      apply eq_univ_of_forall
      intro x
      exact lt_of_lt_of_le ht (powerWeibullTransform_nonneg k x)
    change (((expMeasure 1).map (powerWeibullTransform k)) (Ioi t)).toReal = _
    rw [Measure.map_apply (continuous_powerWeibullTransform k).measurable measurableSet_Ioi,
      he, measure_univ, ENNReal.toReal_one]

def uniformPowerIndexLaw (n k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(iidStream (uniformSource n)).map (uniformPowerIndex n k),
    Measure.isProbabilityMeasure_map (measurable_uniformPowerIndex n k).aemeasurable⟩

theorem uniformPowerIndexLaw_real_Ioi (n k : ℕ) (t : ℝ) :
    (uniformPowerIndexLaw n k : Measure ℝ).real (Ioi t) = uniformPowerIndexSurvival n k t := by
  change (((iidStream (uniformSource n)).map (uniformPowerIndex n k)) (Ioi t)).toReal = _
  rw [Measure.map_apply (measurable_uniformPowerIndex n k) measurableSet_Ioi]
  rfl

theorem tendsto_uniformPowerIndexLaw (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => uniformPowerIndexLaw n k) atTop (𝓝 (powerWeibullLaw k)) := by
  apply probabilityMeasure_tendsto_of_Ioi
  intro t
  have hk0 : 0 < k := by omega
  by_cases ht : t ≤ 0
  · simpa only [uniformPowerIndexLaw_real_Ioi, uniformPowerIndexSurvival_of_nonpos _ k hk0 ht,
      powerWeibullLaw_real_Ioi_of_nonpos k hk0 ht] using
        (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  · have ht' : 0 ≤ t := (lt_of_not_ge ht).le
    simpa only [uniformPowerIndexLaw_real_Ioi, powerWeibullLaw_real_Ioi k hk0 ht'] using
      tendsto_uniformPowerIndexSurvival k hk ht'

end ProbabilityPowering

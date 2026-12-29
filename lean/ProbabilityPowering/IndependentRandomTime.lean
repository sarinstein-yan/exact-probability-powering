import ProbabilityPowering.PathHittingTime
import ProbabilityPowering.RandomTimeEvaluation

set_option autoImplicit false

/-! # Poisson counts at an independent random time on the original oracle -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

theorem measurable_poissonPMF_rate (r : ℝ≥0) (c : ℕ) :
    Measurable (fun t : ℝ≥0 => poissonPMF (r * t) c) := by
  change Measurable (fun t : ℝ≥0 => ENNReal.ofReal (poissonPMFReal (r * t) c))
  unfold poissonPMFReal
  fun_prop

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem clockLabelProcess_rightSampleEvent_probability (p : PMF α) (a : α) (t : ℝ≥0) (c : ℕ) :
    ((clockedOracleLaw p).map (clockLabelProcess a))
      {X | (X, t) ∈ rightSampleEvent c} = poissonPMF (sourceRates p a * t) c := by
  have hE : MeasurableSet {X : ℝ≥0 → ℕ | (X, t) ∈ rightSampleEvent c} :=
    (measurableSet_rightSampleEvent c).preimage (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply (measurable_clockLabelProcess a) hE]
  calc
    _ = clockedOracleLaw p {z | clockLabelProcess a z t = c} := by
      apply measure_congr
      exact eventuallyEq_set.mpr (clockedOracle_ae_rightSampleEvent p a (fun _ => t) c)
    _ = poissonMeasure (sourceRates p a * t) {c} := by
      have hm : Measurable (fun z => clockLabelProcess a z t) :=
        (measurable_pi_apply t).comp (measurable_clockLabelProcess a)
      rw [← clockedOracle_labelProcess_marginal p a t, Measure.map_apply hm (measurableSet_singleton c)]
      rfl
    _ = _ := PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)

/-- Exact random-time mixture law. Independence is required for the full
selected path; the conclusion concerns the actual marked clock counts. -/
theorem clockLabelProcess_independentTime_probability (p : PMF α) (a : α)
    (T : ((ℕ → α) × (ℕ → ℝ)) → ℝ≥0) (hT : Measurable T)
    (hI : IndepFun (clockLabelProcess a) T (clockedOracleLaw p)) (c : ℕ) :
    clockedOracleLaw p {z | clockLabelProcess a z (T z) = c} =
      ∫⁻ z, poissonPMF (sourceRates p a * T z) c ∂clockedOracleLaw p := by
  let μ := clockedOracleLaw p
  let X := clockLabelProcess a
  let E : Set (ℝ≥0 × (ℝ≥0 → ℕ)) := Prod.swap ⁻¹' rightSampleEvent c
  have hE : MeasurableSet E := (measurableSet_rightSampleEvent c).preimage measurable_swap
  have hX : Measurable X := measurable_clockLabelProcess a
  have hmap : μ.map (fun z => (T z, X z)) = (μ.map T).prod (μ.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hX.aemeasurable).mp hI.symm
  calc
    _ = μ ((fun z => (T z, X z)) ⁻¹' E) := by
      apply measure_congr
      exact eventuallyEq_set.mpr ((clockedOracle_ae_rightSampleEvent p a T c).mono
        (fun _ h => h.symm))
    _ = (μ.map (fun z => (T z, X z))) E :=
      (Measure.map_apply (hT.prodMk hX) hE).symm
    _ = ((μ.map T).prod (μ.map X)) E := by rw [hmap]
    _ = ∫⁻ t, (μ.map X) {Y | (Y, t) ∈ rightSampleEvent c} ∂μ.map T := Measure.prod_apply hE
    _ = ∫⁻ t, poissonPMF (sourceRates p a * t) c ∂μ.map T := by
      apply lintegral_congr
      intro t
      exact clockLabelProcess_rightSampleEvent_probability p a t c
    _ = _ := lintegral_map (measurable_poissonPMF_rate (sourceRates p a) c) hT

theorem clockLabelProcess_outsideTime_probability (p : PMF α) (a : α) (k c : ℕ) :
    clockedOracleLaw p {z | clockLabelProcess a z
      (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toNNReal = c} =
      ∫⁻ z, poissonPMF (sourceRates p a *
        (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toNNReal) c ∂clockedOracleLaw p := by
  apply clockLabelProcess_independentTime_probability
  · exact ENNReal.measurable_toNNReal.comp (measurable_clockedSubcollectionTime k _)
  · exact (clockLabelProcess_indep_outsideCollisionTime p a k).comp
      measurable_id ENNReal.measurable_toNNReal

theorem clockLabelProcess_outsideTime_one_probability (p : PMF α) (a : α) (k : ℕ) :
    clockedOracleLaw p {z | clockLabelProcess a z
      (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toNNReal = 1} =
      ∫⁻ z, ENNReal.ofReal (mass p a * (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toReal *
        Real.exp (-(mass p a * (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toReal)))
        ∂clockedOracleLaw p := by
  rw [clockLabelProcess_outsideTime_probability]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (poissonPMFReal _ 1) = _
  simp only [poissonPMFReal, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    NNReal.coe_mul, sourceRates, NNReal.coe_mk]
  change ENNReal.ofReal (Real.exp (-(mass p a *
      (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toReal)) *
        (mass p a * (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toReal)) = _
  congr 1
  ring

end ProbabilityPowering

import ProbabilityPowering.ConditionalPoissonLaw
import ProbabilityPowering.IntersectionCompactLimit
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

set_option autoImplicit false

/-! # Actual mixed Poisson probability measures and their bounded mass kernels -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical

theorem continuous_poissonMass_rate (j : ℕ) :
    Continuous (fun r : ℝ≥0 => poissonPMFReal r j) := by
  unfold poissonPMFReal
  fun_prop

theorem poissonMass_unit (r : ℝ≥0) (j : ℕ) :
    0 ≤ poissonPMFReal r j ∧ poissonPMFReal r j ≤ 1 := by
  rw [← poissonProbabilityLaw_real_singleton r j]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem measurable_poissonMeasure_rate : Measurable poissonMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [poissonMeasure, PMF.toMeasure_apply _ hs]
  apply Measurable.ennreal_tsum
  intro j
  by_cases hj : j ∈ s
  · simp only [Set.indicator_of_mem hj]
    exact ENNReal.measurable_ofReal.comp (continuous_poissonMass_rate j).measurable
  · simp only [Set.indicator_of_notMem hj]
    exact measurable_const

def mixedPoissonLaw {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (rate : X → ℝ≥0) (hr : Measurable rate) : ProbabilityMeasure ℕ :=
  ⟨(ν : Measure X).bind (fun x => poissonMeasure (rate x)), ⟨by
    rw [Measure.bind_apply (m := (ν : Measure X)) (f := fun x => poissonMeasure (rate x)) MeasurableSet.univ
      (measurable_poissonMeasure_rate.comp hr).aemeasurable]
    simp⟩⟩

theorem mixedPoissonLaw_real_singleton {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (rate : X → ℝ≥0) (hr : Measurable rate) (j : ℕ) :
    (mixedPoissonLaw ν rate hr : Measure ℕ).real {j} =
      ∫ x, poissonPMFReal (rate x) j ∂(ν : Measure X) := by
  change (((ν : Measure X).bind (fun x => poissonMeasure (rate x))) {j}).toReal = _
  rw [Measure.bind_apply (m := (ν : Measure X)) (f := fun x => poissonMeasure (rate x)) (measurableSet_singleton j)
    (measurable_poissonMeasure_rate.comp hr).aemeasurable]
  simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  change (∫⁻ x, ENNReal.ofReal (poissonPMFReal (rate x) j) ∂(ν : Measure X)).toReal = _
  have h := integral_toReal (μ := (ν : Measure X))
    (f := fun x => ENNReal.ofReal (poissonPMFReal (rate x) j))
    (((continuous_poissonMass_rate j).measurable.comp hr).ennreal_ofReal.aemeasurable)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
  simpa only [ENNReal.toReal_ofReal (poissonMass_unit _ _).1] using h.symm

def nonnegativeIntersectionRate {k : ℕ} (x : Fin k → ℝ) : ℝ≥0 :=
  ⟨∏ i, max (x i) 0, Finset.prod_nonneg (fun _ _ => le_max_right _ _)⟩

theorem continuous_nonnegativeIntersectionRate (k : ℕ) :
    Continuous (nonnegativeIntersectionRate (k := k)) := by
  apply Continuous.subtype_mk
  fun_prop

def boundedPoissonMassKernel (k j : ℕ) : BoundedContinuousFunction (Fin k → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => poissonPMFReal (nonnegativeIntersectionRate x) j,
      (continuous_poissonMass_rate j).comp (continuous_nonnegativeIntersectionRate k)⟩ 1
    (fun x y => by
      rw [Real.dist_eq]
      change |poissonPMFReal (nonnegativeIntersectionRate x) j -
        poissonPMFReal (nonnegativeIntersectionRate y) j| ≤ 1
      exact abs_le.mpr
        ⟨by linarith [(poissonMass_unit (nonnegativeIntersectionRate x) j).1,
            (poissonMass_unit (nonnegativeIntersectionRate y) j).2],
          by linarith [(poissonMass_unit (nonnegativeIntersectionRate x) j).2,
            (poissonMass_unit (nonnegativeIntersectionRate y) j).1]⟩)

theorem boundedPoissonMassKernel_unit (k j : ℕ) (x : Fin k → ℝ) :
    0 ≤ boundedPoissonMassKernel k j x ∧ boundedPoissonMassKernel k j x ≤ 1 :=
  poissonMass_unit _ _

theorem boundedPoissonMassKernel_of_nonneg {k : ℕ} (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) (j : ℕ) :
    boundedPoissonMassKernel k j x = poissonIntersectionMass x j := by
  change Real.exp (-(∏ i, max (x i) 0)) * (∏ i, max (x i) 0) ^ j /
    (j.factorial : ℝ) = _
  simp only [max_eq_left (hx _), poissonIntersectionMass]

end ProbabilityPowering

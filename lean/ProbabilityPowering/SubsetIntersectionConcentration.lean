import ProbabilityPowering.FiniteSecondMoment
import ProbabilityPowering.SubsetPairNegativeCorrelation

set_option autoImplicit false

/-! # Conditional variance and small-intersection probability -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance intersectionConcentrationMeasurable : MeasurableSpace (Finset α) := ⊤

def conditionedSubsetVector {m : ℕ} (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ) :
    Measure (Fin m → Finset α) :=
  ProbabilityTheory.cond (independentSubsetVectorMeasure p) {s | ∀ i, (s i).card = d i}

omit [DecidableEq α] [Fintype α] in
theorem conditionedSubsetVector_isProbability {m : ℕ}
    (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    IsProbabilityMeasure (conditionedSubsetVector p d) :=
  ProbabilityTheory.cond_isProbabilityMeasure hpos

theorem conditioned_intersection_mean {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫ s, ((subsetVectorIntersection s).card : ℝ) ∂conditionedSubsetVector p d) =
      subsetIntersectionMean (Fintype.card α) d := by
  rw [conditionedSubsetVector, integral_cond_real _ _ (Set.to_countable _).measurableSet]
  simpa only [Nat.choose_one_right, Set.indicator_apply, Set.mem_setOf_eq,
    subsetIntersectionMean] using independentSubsetVector_conditional_choose_real p hp d hd 1 hpos

theorem conditioned_intersection_factorial {m : ℕ} (hm : 0 < m)
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (r : ℕ) (hr : r ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫ s, (Nat.descFactorial (subsetVectorIntersection s).card r : ℝ)
      ∂conditionedSubsetVector p d) =
      (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
        (Nat.descFactorial (Fintype.card α) r : ℝ) ^ (m - 1) := by
  rw [conditionedSubsetVector, integral_cond_real _ _ (Set.to_countable _).measurableSet]
  simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
    independentSubsetVector_conditional_factorial hm p hp d hd r hr hpos

theorem conditioned_intersection_variance_le {m : ℕ} (hm : 0 < m)
    (hN : 2 ≤ Fintype.card α)
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫ s, (((subsetVectorIntersection s).card : ℝ) -
      subsetIntersectionMean (Fintype.card α) d) ^ 2 ∂conditionedSubsetVector p d) ≤
      subsetIntersectionMean (Fintype.card α) d := by
  letI := conditionedSubsetVector_isProbability p d hpos
  rw [← conditioned_intersection_mean p hp d hd hpos]
  apply finite_nat_variance_le_mean
  simp_rw [← Nat.cast_descFactorial_two]
  rw [conditioned_intersection_factorial hm p hp d hd 2 hN hpos,
    conditioned_intersection_mean p hp d hd hpos]
  exact subsetIntersection_second_factorial_le hm _ hN d hd

/-- The variance bound also holds on singleton and empty ambient alphabets. -/
theorem conditioned_intersection_variance_le_all {m : ℕ} (hm : 0 < m)
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫ s, (((subsetVectorIntersection s).card : ℝ) -
      subsetIntersectionMean (Fintype.card α) d) ^ 2 ∂conditionedSubsetVector p d) ≤
      subsetIntersectionMean (Fintype.card α) d := by
  by_cases hN : 2 ≤ Fintype.card α
  · exact conditioned_intersection_variance_le hm hN p hp d hd hpos
  · letI := conditionedSubsetVector_isProbability p d hpos
    rw [← conditioned_intersection_mean p hp d hd hpos]
    apply finite_nat_variance_le_mean
    have he (s : Fin m → Finset α) :
        ((subsetVectorIntersection s).card : ℝ) * (((subsetVectorIntersection s).card : ℝ) - 1) = 0 := by
      have hs := Finset.card_le_univ (subsetVectorIntersection s)
      have hz : (subsetVectorIntersection s).card = 0 ∨ (subsetVectorIntersection s).card = 1 := by omega
      rcases hz with hz | hz <;> rw [hz] <;> norm_num
    simp_rw [he, integral_zero]
    exact sq_nonneg _

def conditionalIntersectionSmallProbability {m : ℕ}
    (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ) : ℝ :=
  (independentSubsetVectorMeasure p).real
    ({s | ∀ i, (s i).card = d i} ∩ {s | (subsetVectorIntersection s).card ≤ 1}) /
      (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i}

theorem conditionalIntersectionSmallProbability_unit {m : ℕ}
    (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ) :
    0 ≤ conditionalIntersectionSmallProbability p d ∧ conditionalIntersectionSmallProbability p d ≤ 1 := by
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  unfold conditionalIntersectionSmallProbability
  exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)) measureReal_nonneg

theorem conditionalIntersectionSmallProbability_eq {m : ℕ}
    (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ) :
    conditionalIntersectionSmallProbability p d =
      (conditionedSubsetVector p d).real {s | (subsetVectorIntersection s).card ≤ 1} := by
  rw [conditionedSubsetVector, Measure.real,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet]
  simp only [conditionalIntersectionSmallProbability, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Measure.real, div_eq_mul_inv, mul_comm]

theorem conditionalIntersectionSmallProbability_le {m : ℕ} (hm : 0 < m)
    (hN : 2 ≤ Fintype.card α)
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0)
    (hM : 2 ≤ subsetIntersectionMean (Fintype.card α) d) :
    conditionalIntersectionSmallProbability p d ≤ 4 / subsetIntersectionMean (Fintype.card α) d := by
  letI := conditionedSubsetVector_isProbability p d hpos
  rw [conditionalIntersectionSmallProbability_eq]
  have hv := conditioned_intersection_variance_le hm hN p hp d hd hpos
  rw [← conditioned_intersection_mean p hp d hd hpos] at hv hM ⊢
  exact (finite_nat_small_probability_le _ _ hv (by linarith)).trans (mean_div_centered_square_le _ hM)

end ProbabilityPowering

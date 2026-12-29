import ProbabilityPowering.BonferroniMoments

set_option autoImplicit false

/-! # Explicit finite conditional zero-probability bounds for intersections -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

def intersectionBinomialMoment {m : ℕ} (N : ℕ) (d : Fin m → ℕ) (r : ℕ) : ℝ :=
  (Nat.choose N r : ℝ) * ∏ i, ((Nat.choose (d i) r : ℝ) / (Nat.choose N r : ℝ))

def intersectionBonferroniSum {m : ℕ} (N : ℕ) (d : Fin m → ℕ) (t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * intersectionBinomialMoment N d r

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance subsetBonferroniMeasurableSpace : MeasurableSpace (Finset α) := ⊤

theorem independentSubsetVector_conditional_zero_bonferroni {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) (t : ℕ) :
    intersectionBonferroniSum (Fintype.card α) d (2 * t + 1) ≤
      (independentSubsetVectorMeasure p).real
        {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = 0} /
        (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} ∧
    (independentSubsetVectorMeasure p).real
        {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = 0} /
        (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} ≤
      intersectionBonferroniSum (Fintype.card α) d (2 * t) := by
  have h := finite_conditional_bonferroni (independentSubsetVectorMeasure p)
    {s | ∀ i, (s i).card = d i} (fun s => (subsetVectorIntersection s).card) t
  have hm (r : ℕ) : conditionalChooseMoment (independentSubsetVectorMeasure p)
      {s | ∀ i, (s i).card = d i} (fun s => (subsetVectorIntersection s).card) r =
      intersectionBinomialMoment (Fintype.card α) d r := by
    simpa only [conditionalChooseMoment, intersectionBinomialMoment, Set.mem_setOf_eq] using
      independentSubsetVector_conditional_choose_real p hp d hd r hpos
  simp_rw [hm] at h
  exact h

end ProbabilityPowering

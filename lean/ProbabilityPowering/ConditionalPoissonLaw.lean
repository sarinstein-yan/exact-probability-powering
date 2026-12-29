import ProbabilityPowering.DiscreteProbabilityLimit

set_option autoImplicit false

/-! # Full conditional Poisson laws for critical subset intersections

The limit is a probability measure on all natural numbers, not just a
claim about the mass at zero or a finite list of moments.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical

def poissonProbabilityLaw (rate : ℝ≥0) : ProbabilityMeasure ℕ :=
  ⟨poissonMeasure rate, inferInstance⟩

theorem poissonProbabilityLaw_real_singleton (rate : ℝ≥0) (j : ℕ) :
    (poissonProbabilityLaw rate : Measure ℕ).real {j} = poissonPMFReal rate j := by
  change ((poissonPMF rate).toMeasure {j}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  exact ENNReal.toReal_ofReal poissonPMFReal_nonneg

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance conditionalPoissonLawMeasurableSpace : MeasurableSpace (Finset α) := ⊤

def conditionalIntersectionLaw {m : ℕ}
    (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ) : ProbabilityMeasure ℕ :=
  conditionalNatLaw (independentSubsetVectorMeasure p)
    {s | ∀ i, (s i).card = d i} (fun s => (subsetVectorIntersection s).card)
    (measurable_of_countable _)

theorem conditionalIntersectionLaw_real_singleton {k : ℕ} (n : ℕ)
    (p : Fin k → PMF (Finset (Fin (n + 1)))) (d : Fin k → ℕ)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) (j : ℕ) :
    (conditionalIntersectionLaw p d : Measure ℕ).real {j} =
      conditionalIntersectionPoint n p d j := by
  exact conditionalNatLaw_real_singleton _ _ (Set.to_countable _).measurableSet _ _ hpos j

theorem conditionalIntersectionPoint_unit {k : ℕ} (n : ℕ)
    (p : Fin k → PMF (Finset (Fin (n + 1)))) (d : Fin k → ℕ) (j : ℕ) :
    0 ≤ conditionalIntersectionPoint n p d j ∧ conditionalIntersectionPoint n p d j ≤ 1 := by
  by_cases hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} = 0
  · simp only [conditionalIntersectionPoint, measureReal_def, hpos, ENNReal.toReal_zero,
      div_zero, le_refl, zero_le_one, and_self]
  · rw [← conditionalIntersectionLaw_real_singleton n p d hpos j]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem tendsto_conditionalIntersectionLaw (k : ℕ) (hk : 2 ≤ k)
    (p : (n : ℕ) → Fin k → PMF (Finset (Fin (n + 1))))
    (hp : ∀ n i, SubsetExchangeable (p n i))
    (d : ℕ → Fin k → ℕ) (hsize : ∀ n i, d n i ≤ n + 1)
    (hpos : ∀ᶠ n in atTop,
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i))) :
    Tendsto (fun n => conditionalIntersectionLaw (p n) (d n)) atTop
      (𝓝 (poissonProbabilityLaw ⟨∏ i, x i, Finset.prod_nonneg (fun i _ => (hx i).le)⟩)) := by
  apply nat_probability_tendsto_of_singletons
  intro j
  rw [poissonProbabilityLaw_real_singleton]
  have h := tendsto_conditionalIntersectionPoint k hk p hp d hsize hpos x hx hd j
  apply h.congr'
  filter_upwards [hpos] with n hn
  exact (conditionalIntersectionLaw_real_singleton n (p n) (d n) hn j).symm

end ProbabilityPowering

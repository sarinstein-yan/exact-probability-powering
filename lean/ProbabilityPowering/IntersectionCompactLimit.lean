import ProbabilityPowering.IntersectionSubsequenceLimit
import ProbabilityPowering.CompactSequentialApproximation

set_option autoImplicit false

/-! # Compact-positive uniformity of all conditional Poisson point masses

Uniformity is over every admissible size vector whose conditioning event
has positive probability, not only over a previously selected sequence.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def normalizedSubsetSizes (n k : ℕ) (d : Fin k → ℕ) : Fin k → ℝ :=
  fun i => (d i : ℝ) / uniformPowerScale n k

def poissonIntersectionMass {k : ℕ} (x : Fin k → ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ)

theorem continuous_poissonIntersectionMass (k j : ℕ) :
    Continuous (fun x : Fin k → ℝ => poissonIntersectionMass x j) := by
  unfold poissonIntersectionMass
  fun_prop

local instance intersectionCompactMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem conditionalIntersectionPoint_uniform_on_compact (k : ℕ) (hk : 2 ≤ k)
    (p : (n : ℕ) → Fin k → PMF (Finset (Fin (n + 1))))
    (hp : ∀ n i, SubsetExchangeable (p n i))
    (K : Set (Fin k → ℝ)) (hK : IsCompact K) (hpositive : ∀ x ∈ K, ∀ i, 0 < x i)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : Fin k → ℕ, (∀ i, d i ≤ n + 1) →
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d i} ≠ 0 →
      normalizedSubsetSizes n k d ∈ K →
      dist (conditionalIntersectionPoint n (p n) d j)
        (poissonIntersectionMass (normalizedSubsetSizes n k d) j) < ε := by
  have h := compact_grid_uniform_of_sequential K hK
    (fun n d => (∀ i, d i ≤ n + 1) ∧
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d i} ≠ 0)
    (fun n d => normalizedSubsetSizes n k d)
    (fun n d => conditionalIntersectionPoint n (p n) d j)
    (fun x => poissonIntersectionMass x j) (continuous_poissonIntersectionMass k j)
    (by
      intro N hN d hv x hx hdx
      exact tendsto_conditionalIntersectionPoint_along k hk N hN (fun n => p (N n))
        (fun n i => hp (N n) i) d (Eventually.of_forall (fun n => (hv n).1))
        (Eventually.of_forall (fun n => (hv n).2)) x (hpositive x hx)
        (tendsto_pi_nhds.1 hdx) j) ε hε
  filter_upwards [h] with n hn
  intro d hd hpos hmem
  exact hn d ⟨hd, hpos⟩ hmem

end ProbabilityPowering

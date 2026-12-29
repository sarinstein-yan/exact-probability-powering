import ProbabilityPowering.OracleIntersectionPoisson
import ProbabilityPowering.IntersectionCompactLimit

set_option autoImplicit false

/-! # Compact-uniform conditional mass approximation for the original oracle -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

local instance oracleIntersectionCompactMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem uniformOracleIntersectionPoint_uniform_on_compact (k : ℕ) (hk : 2 ≤ k)
    (K : Set (Fin k → ℝ)) (hK : IsCompact K) (hpositive : ∀ x ∈ K, ∀ i, 0 < x i)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d : Fin k → ℕ, (∀ i, d i ≤ n + 1) →
      iidStream (uniformSource n)
        {ω | ∀ i : Fin k, (collisionSetFeature k i (decodedBlocks k (by omega) ω i)).card = d i} ≠ 0 →
      normalizedSubsetSizes n k d ∈ K →
      dist (uniformOracleIntersectionCardProbability n k k (by omega) d j)
        (poissonIntersectionMass (normalizedSubsetSizes n k d) j) < ε := by
  have h := conditionalIntersectionPoint_uniform_on_compact k hk
    (fun n i => uniformSetFeatureLaw (α := Fin (n + 1)) k (by omega) i)
    (fun n i => uniformSetFeatureLaw_exchangeable (α := Fin (n + 1)) k (by omega) i)
    K hK hpositive j ε hε
  filter_upwards [h] with n hn
  intro d hd hpos hmem
  rw [uniformOracleIntersectionCardProbability_eq]
  exact hn d hd ((uniformOracle_set_size_probability_eq n k k (by omega) d) ▸ hpos) hmem

end ProbabilityPowering

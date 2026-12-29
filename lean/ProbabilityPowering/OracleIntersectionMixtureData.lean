import ProbabilityPowering.OracleIntersectionCompact
import ProbabilityPowering.DiscreteConditionalMixture
import ProbabilityPowering.CompactKernelMixture
import ProbabilityPowering.PoissonMixture

set_option autoImplicit false

/-! # The actual random sizes, conditional mixture, and limiting mixing law -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical

local instance oracleMixtureDataMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finset (Fin (n + 1))) := ⊤

def uniformOracleSizes (n k : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : Fin k → ℕ :=
  fun i => (collisionSetFeature k i (decodedBlocks k hk ω i)).card

theorem measurable_uniformOracleSizes (n k : ℕ) (hk : 0 < k) :
    Measurable (uniformOracleSizes n k hk) :=
  (measurable_of_countable (fun s : Fin k → Finset (Fin (n + 1)) =>
    fun i => (s i).card)).comp (measurable_uniformOracleSetFeatures n k k hk)

def uniformOracleIntersectionCard (n k : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : ℕ :=
  (subsetVectorIntersection (fun i : Fin k => collisionSetFeature k i (decodedBlocks k hk ω i))).card

theorem measurable_uniformOracleIntersectionCard (n k : ℕ) (hk : 0 < k) :
    Measurable (uniformOracleIntersectionCard n k hk) :=
  (measurable_of_countable (fun s : Fin k → Finset (Fin (n + 1)) =>
    (subsetVectorIntersection s).card)).comp (measurable_uniformOracleSetFeatures n k k hk)

def uniformOracleScaledSizes (n k : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : Fin k → ℝ :=
  normalizedSubsetSizes n k (uniformOracleSizes n k hk ω)

theorem measurable_uniformOracleScaledSizes (n k : ℕ) (hk : 0 < k) :
    Measurable (uniformOracleScaledSizes n k hk) :=
  (measurable_of_countable (normalizedSubsetSizes n k)).comp (measurable_uniformOracleSizes n k hk)

theorem uniformOracleScaledSizes_eq_feature (n k : ℕ) (hk : 0 < k)
    (ω : ℕ → Fin (n + 1)) (i : Fin k) :
    uniformOracleScaledSizes n k hk ω i = uniformPowerSizeFeature n k i (decodedBlocks k hk ω i) := by
  unfold uniformOracleScaledSizes normalizedSubsetSizes uniformOracleSizes
    collisionSetFeature uniformPowerSizeFeature
  split_ifs <;> rfl

theorem uniformOracleScaledSizes_pushforward (n k : ℕ) (hk : 0 < k) :
    vectorPushforwardLaw k (iidStream (uniformSource n)) (uniformOracleScaledSizes n k hk)
      (measurable_uniformOracleScaledSizes n k hk) = uniformPowerSizeVectorLaw n k k hk := by
  apply Subtype.ext
  change (iidStream (uniformSource n)).map (uniformOracleScaledSizes n k hk) = _
  have he : uniformOracleScaledSizes n k hk =
      (fun ω (i : Fin k) => uniformPowerSizeFeature n k i (decodedBlocks k hk ω i)) := by
    funext ω i
    exact uniformOracleScaledSizes_eq_feature n k hk ω i
  rw [he, oracle_uniformPowerSizeVector_law]
  rfl

theorem uniformOracleSizes_bounded (n k : ℕ) (hk : 0 < k)
    (ω : ℕ → Fin (n + 1)) (i : Fin k) : uniformOracleSizes n k hk ω i ≤ n + 1 := by
  simpa only [Fintype.card_fin] using
    Finset.card_le_univ (collisionSetFeature k i (decodedBlocks k hk ω i))

theorem uniformOracleScaledSizes_nonneg (n k : ℕ) (hk : 0 < k)
    (ω : ℕ → Fin (n + 1)) (i : Fin k) : 0 ≤ uniformOracleScaledSizes n k hk ω i :=
  div_nonneg (Nat.cast_nonneg _) (uniformPowerScale_pos n k).le

theorem uniformOracleSizes_fiber (n k : ℕ) (hk : 0 < k) (d : Fin k → ℕ) :
    uniformOracleSizes n k hk ⁻¹' {d} =
      {ω | ∀ i : Fin k, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq,
    funext_iff, uniformOracleSizes]

theorem uniformOracle_conditional_point_integral (n k : ℕ) (hk : 0 < k) (j : ℕ) :
    (∫ ω, uniformOracleIntersectionCardProbability n k k hk (uniformOracleSizes n k hk ω) j
      ∂iidStream (uniformSource n)) =
    (iidStream (uniformSource n)).real {ω | uniformOracleIntersectionCard n k hk ω = j} := by
  have h := conditional_fiber_ratio_integral (iidStream (uniformSource n))
    (uniformOracleSizes n k hk) (measurable_uniformOracleSizes n k hk)
    {ω | uniformOracleIntersectionCard n k hk ω = j}
    ((measurable_uniformOracleIntersectionCard n k hk) (measurableSet_singleton j))
  simp only [uniformOracleSizes_fiber] at h
  exact h

theorem uniformOracle_conditional_point_unit (n k : ℕ) (hk : 0 < k) (d : Fin k → ℕ) (j : ℕ) :
    0 ≤ uniformOracleIntersectionCardProbability n k k hk d j ∧
      uniformOracleIntersectionCardProbability n k k hk d j ≤ 1 := by
  rw [uniformOracleIntersectionCardProbability_eq]
  exact conditionalIntersectionPoint_unit n _ d j

def powerWeibullSizeVectorLaw (k : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  ProbabilityMeasure.pi (fun _ : Fin k => powerWeibullLaw k)

theorem powerWeibullSizeVectorLaw_positive (k : ℕ) (hk : 0 < k) :
    ∀ᵐ x ∂(powerWeibullSizeVectorLaw k : Measure (Fin k → ℝ)), ∀ i, 0 < x i := by
  have hone : (powerWeibullLaw k : Measure ℝ) (Ioi 0) = 1 := by
    rw [powerWeibullLaw_Ioi k hk (le_refl 0)]
    simp [hk.ne']
  have hpos : ∀ᵐ x ∂(powerWeibullLaw k : Measure ℝ), 0 < x :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 hone
  apply (ae_all_iff).2
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => (powerWeibullLaw k : Measure ℝ))
    (i := i) hpos

def powerIntersectionMixedLaw (k : ℕ) : ProbabilityMeasure ℕ :=
  mixedPoissonLaw (powerWeibullSizeVectorLaw k) nonnegativeIntersectionRate
    (continuous_nonnegativeIntersectionRate k).measurable

theorem powerIntersectionMixedLaw_real_singleton (k j : ℕ) :
    (powerIntersectionMixedLaw k : Measure ℕ).real {j} =
      ∫ x, boundedPoissonMassKernel k j x ∂(powerWeibullSizeVectorLaw k : Measure (Fin k → ℝ)) :=
  mixedPoissonLaw_real_singleton _ _ _ j

end ProbabilityPowering

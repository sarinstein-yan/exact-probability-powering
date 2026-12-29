import ProbabilityPowering.SubsetIntersectionConcentration
import ProbabilityPowering.EarlyIntersectionScale
import ProbabilityPowering.OracleIntersectionMixtureData

set_option autoImplicit false

/-! # Prefix subset sizes and conditional small-intersection probabilities

The number m of sets is independent of the powering exponent k. Every random
variable here is a function of the original IID oracle's decoded blocks.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

local instance prefixIntersectionMeasurable (n : ℕ) : MeasurableSpace (Finset (Fin (n + 1))) := ⊤

def uniformOraclePrefixSizes (n k m : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : Fin m → ℕ :=
  fun i => (collisionSetFeature k i (decodedBlocks k hk ω i)).card

def uniformOraclePrefixCard (n k m : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : ℕ :=
  (subsetVectorIntersection (fun i : Fin m => collisionSetFeature k i (decodedBlocks k hk ω i))).card

theorem measurable_uniformOraclePrefixSizes (n k m : ℕ) (hk : 0 < k) :
    Measurable (uniformOraclePrefixSizes n k m hk) :=
  (measurable_of_countable (fun s : Fin m → Finset (Fin (n + 1)) => fun i => (s i).card)).comp
    (measurable_uniformOracleSetFeatures n k m hk)

theorem measurable_uniformOraclePrefixCard (n k m : ℕ) (hk : 0 < k) :
    Measurable (uniformOraclePrefixCard n k m hk) :=
  (measurable_of_countable (fun s : Fin m → Finset (Fin (n + 1)) => (subsetVectorIntersection s).card)).comp
    (measurable_uniformOracleSetFeatures n k m hk)

def uniformOraclePrefixScaledSizes (n k m : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : Fin m → ℝ :=
  normalizedPrefixSizes n k (uniformOraclePrefixSizes n k m hk ω)

theorem measurable_uniformOraclePrefixScaledSizes (n k m : ℕ) (hk : 0 < k) :
    Measurable (uniformOraclePrefixScaledSizes n k m hk) :=
  (measurable_of_countable (normalizedPrefixSizes n k)).comp (measurable_uniformOraclePrefixSizes n k m hk)

theorem uniformOraclePrefixScaledSizes_pushforward (n k m : ℕ) (hk : 0 < k) :
    vectorPushforwardLaw m (iidStream (uniformSource n)) (uniformOraclePrefixScaledSizes n k m hk)
      (measurable_uniformOraclePrefixScaledSizes n k m hk) = uniformPowerSizeVectorLaw n k m hk := by
  apply Subtype.ext
  change (iidStream (uniformSource n)).map (uniformOraclePrefixScaledSizes n k m hk) = _
  have he : uniformOraclePrefixScaledSizes n k m hk =
      (fun ω (i : Fin m) => uniformPowerSizeFeature n k i (decodedBlocks k hk ω i)) := by
    funext ω i
    unfold uniformOraclePrefixScaledSizes normalizedPrefixSizes uniformOraclePrefixSizes
      collisionSetFeature uniformPowerSizeFeature
    split_ifs <;> rfl
  rw [he, oracle_uniformPowerSizeVector_law]
  rfl

theorem uniformOraclePrefixSizes_bounded (n k m : ℕ) (hk : 0 < k)
    (ω : ℕ → Fin (n + 1)) (i : Fin m) : uniformOraclePrefixSizes n k m hk ω i ≤ n + 1 := by
  simpa only [Fintype.card_fin] using Finset.card_le_univ (collisionSetFeature k i (decodedBlocks k hk ω i))

theorem uniformOraclePrefixSizes_fiber (n k m : ℕ) (hk : 0 < k) (d : Fin m → ℕ) :
    uniformOraclePrefixSizes n k m hk ⁻¹' {d} =
      {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff,
    uniformOraclePrefixSizes]

theorem uniformOraclePrefix_conditional_small_eq (n k m : ℕ) (hk : 0 < k) (d : Fin m → ℕ) :
    conditionalIntersectionSmallProbability
      (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i) d =
      (iidStream (uniformSource n)).real
        ((uniformOraclePrefixSizes n k m hk ⁻¹' {d}) ∩ {ω | uniformOraclePrefixCard n k m hk ω ≤ 1}) /
      (iidStream (uniformSource n)).real (uniformOraclePrefixSizes n k m hk ⁻¹' {d}) := by
  rw [conditionalIntersectionSmallProbability,
    ← oracle_uniformBlockSetFeatures_law (α := Fin (n + 1)) k m hk]
  simp only [Measure.real, Measure.map_apply (measurable_uniformOracleSetFeatures n k m hk)
    (Set.to_countable _).measurableSet, Set.preimage_inter, Set.preimage_setOf_eq,
    uniformOraclePrefixSizes_fiber, uniformOraclePrefixCard]
  rfl

theorem uniformOraclePrefix_conditional_small_integral (n k m : ℕ) (hk : 0 < k) :
    (∫ ω, conditionalIntersectionSmallProbability
      (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)
        (uniformOraclePrefixSizes n k m hk ω) ∂iidStream (uniformSource n)) =
      (iidStream (uniformSource n)).real {ω | uniformOraclePrefixCard n k m hk ω ≤ 1} := by
  simp_rw [uniformOraclePrefix_conditional_small_eq]
  exact conditional_fiber_ratio_integral (iidStream (uniformSource n))
    (uniformOraclePrefixSizes n k m hk) (measurable_uniformOraclePrefixSizes n k m hk)
    _ ((measurable_uniformOraclePrefixCard n k m hk)
      (Set.to_countable {j : ℕ | j ≤ 1}).measurableSet)

theorem uniformOraclePrefix_conditional_variance_le
    (n k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ n + 1)
    (hpos : iidStream (uniformSource n) (uniformOraclePrefixSizes n k m hk ⁻¹' {d}) ≠ 0) :
    (∫ ω, (if ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i then
      ((uniformOraclePrefixCard n k m hk ω : ℝ) - subsetIntersectionMean (n + 1) d) ^ 2 else 0)
      ∂iidStream (uniformSource n)) /
      (iidStream (uniformSource n)).real (uniformOraclePrefixSizes n k m hk ⁻¹' {d}) ≤
        subsetIntersectionMean (n + 1) d := by
  have hpos' : independentSubsetVectorMeasure
      (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)
      {s | ∀ i, (s i).card = d i} ≠ 0 := by
    simpa only [uniformOraclePrefixSizes_fiber, uniformOracle_set_size_probability_eq] using hpos
  have h := conditioned_intersection_variance_le_all hm
    (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)
    (fun i => uniformSetFeatureLaw_exchangeable k hk i) d
    (by simpa only [Fintype.card_fin] using hd) hpos'
  rw [conditionedSubsetVector, integral_cond_real _ _ (Set.to_countable _).measurableSet,
    ← oracle_uniformBlockSetFeatures_law (α := Fin (n + 1)) k m hk,
    integral_map (measurable_uniformOracleSetFeatures n k m hk).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at h
  simpa only [Measure.real, Measure.map_apply (measurable_uniformOracleSetFeatures n k m hk)
      (Set.to_countable _).measurableSet, Set.preimage_setOf_eq, Set.indicator_apply,
    Set.mem_setOf_eq, Fintype.card_fin, uniformOraclePrefixSizes_fiber, uniformOraclePrefixCard,
    uniformSource] using h

theorem powerWeibull_prefix_positive (k m : ℕ) (hk : 0 < k) :
    ∀ᵐ x ∂(ProbabilityMeasure.pi (fun _ : Fin m => powerWeibullLaw k) : Measure (Fin m → ℝ)),
      ∀ i, 0 < x i := by
  have hone : (powerWeibullLaw k : Measure ℝ) (Ioi 0) = 1 := by
    rw [powerWeibullLaw_Ioi k hk (le_refl 0)]
    simp [hk.ne']
  have hpos : ∀ᵐ x ∂(powerWeibullLaw k : Measure ℝ), 0 < x :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 hone
  apply (ae_all_iff).2
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => (powerWeibullLaw k : Measure ℝ)) (i := i) hpos

end ProbabilityPowering

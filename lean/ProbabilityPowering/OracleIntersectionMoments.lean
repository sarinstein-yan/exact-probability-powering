import ProbabilityPowering.SubsetFactorialMoments

set_option autoImplicit false

/-! # Conditional intersection moments on the actual IID oracle

The first set is the entire seen set, including the winning label. Later
sets are the nonwinning exemption sets. The theorem concerns the decoded
blocks of the original source, not an unrelated uniform-subset model.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance oracleIntersectionMomentMeasurableSpace : MeasurableSpace (Finset α) := ⊤

theorem conditional_intersection_factorial_of_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (hm : 0 < m) (F : Ω → Fin m → Finset α) (hF : Measurable F)
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (hlaw : μ.map F = independentSubsetVectorMeasure p)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (r : ℕ) (hr : r ≤ Fintype.card α)
    (hpos : μ {ω | ∀ i, (F ω i).card = d i} ≠ 0) :
    (∫ ω, (if ∀ i, (F ω i).card = d i then
      (Nat.descFactorial (subsetVectorIntersection (F ω)).card r : ℝ) else 0) ∂μ) /
      μ.real {ω | ∀ i, (F ω i).card = d i} =
        (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
          (Nat.descFactorial (Fintype.card α) r : ℝ) ^ (m - 1) := by
  have he : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} =
      μ {ω | ∀ i, (F ω i).card = d i} := by
    rw [← hlaw, Measure.map_apply hF (Set.to_countable _).measurableSet]
    rfl
  have h := independentSubsetVector_conditional_factorial hm p hp d hd r hr (he ▸ hpos)
  rw [← hlaw, integral_map hF.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at h
  simpa only [measureReal_def, Measure.map_apply hF (Set.to_countable _).measurableSet,
    Set.preimage_setOf_eq] using h

variable [Nonempty α]

theorem uniformBlockIntersection_conditional_factorial
    (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (r : ℕ) (hr : r ≤ Fintype.card α)
    (hpos : (iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk))
      {ω | ∀ i : Fin m, (collisionSetFeature k i (ω i)).card = d i} ≠ 0) :
    (∫ ω, (if ∀ i : Fin m, (collisionSetFeature k i (ω i)).card = d i then
      (Nat.descFactorial (subsetVectorIntersection
        (fun i : Fin m => collisionSetFeature k i (ω i))).card r : ℝ) else 0)
      ∂iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)) /
      (iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)).real
        {ω | ∀ i : Fin m, (collisionSetFeature k i (ω i)).card = d i} =
      (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
        (Nat.descFactorial (Fintype.card α) r : ℝ) ^ (m - 1) := by
  exact conditional_intersection_factorial_of_map
    (iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)) hm
    (fun ω (i : Fin m) => collisionSetFeature k i (ω i))
    (measurable_pi_lambda _ (fun i : Fin m =>
      (measurable_of_countable (collisionSetFeature (α := α) k i)).comp (measurable_pi_apply (i : ℕ))))
    (fun i => uniformSetFeatureLaw (α := α) k hk i)
    (fun i => uniformSetFeatureLaw_exchangeable (α := α) k hk i)
    (uniformBlockSetFeatures_law (α := α) k m hk) d hd r hr hpos

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem oracle_intersection_conditional_factorial
    (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (r : ℕ) (hr : r ≤ Fintype.card α)
    (hpos : (iidStream (PMF.uniformOfFintype α))
      {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i} ≠ 0) :
    (∫ ω, (if ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i then
      (Nat.descFactorial (subsetVectorIntersection
        (fun i : Fin m => collisionSetFeature k i (decodedBlocks k hk ω i))).card r : ℝ) else 0)
      ∂iidStream (PMF.uniformOfFintype α)) /
      (iidStream (PMF.uniformOfFintype α)).real
        {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i} =
      (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
        (Nat.descFactorial (Fintype.card α) r : ℝ) ^ (m - 1) := by
  exact conditional_intersection_factorial_of_map (iidStream (PMF.uniformOfFintype α)) hm
    (fun ω (i : Fin m) => collisionSetFeature k i (decodedBlocks k hk ω i))
    (measurable_pi_lambda _ (fun i : Fin m =>
      (measurable_of_countable (collisionSetFeature (α := α) k i)).comp
        ((measurable_pi_apply (i : ℕ)).comp (measurable_decodedBlocks hk))))
    (fun i => uniformSetFeatureLaw (α := α) k hk i)
    (fun i => uniformSetFeatureLaw_exchangeable (α := α) k hk i)
    (oracle_uniformBlockSetFeatures_law (α := α) k m hk) d hd r hr hpos

end ProbabilityPowering

import ProbabilityPowering.UniformPowerSizeVector
import ProbabilityPowering.ExchangeableSubsets

set_option autoImplicit false

/-! # Independent exchangeable subsets remain independent given their sizes -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance : MeasurableSpace (Finset α) := ⊤

def independentSubsetVectorMeasure {m : ℕ} (p : Fin m → PMF (Finset α)) :
    Measure (Fin m → Finset α) := Measure.pi (fun i => (p i).toMeasure)

instance {m : ℕ} (p : Fin m → PMF (Finset α)) : IsProbabilityMeasure (independentSubsetVectorMeasure p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => (p i).toMeasure)))

omit [DecidableEq α] in
theorem independentSubsetVector_singleton {m : ℕ} (p : Fin m → PMF (Finset α)) (s : Fin m → Finset α) :
    independentSubsetVectorMeasure p {s} = ∏ i, p i (s i) := by
  rw [independentSubsetVectorMeasure, Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

omit [DecidableEq α] in
theorem independentSubsetVector_sizes {m : ℕ} (p : Fin m → PMF (Finset α)) (d : Fin m → ℕ) :
    independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} =
      ∏ i, (p i).map Finset.card (d i) := by
  have he : {s : Fin m → Finset α | ∀ i, (s i).card = d i} =
      Set.univ.pi (fun i => {s : Finset α | s.card = d i}) := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const]
  rw [independentSubsetVectorMeasure, he, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  change (p i).toMeasure (Finset.card ⁻¹' {d i}) = _
  rw [← PMF.toMeasure_map_apply Finset.card (p i) {d i} (measurable_of_countable _)
    (measurableSet_singleton _), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem independentSubsetVector_exchangeable_factorization {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i)) (s : Fin m → Finset α) :
    independentSubsetVectorMeasure p {s} =
      independentSubsetVectorMeasure p {u | ∀ i, (u i).card = (s i).card} *
        ∏ i, (Nat.choose (Fintype.card α) (s i).card : ℝ≥0∞)⁻¹ := by
  rw [independentSubsetVector_singleton, independentSubsetVector_sizes]
  simp_rw [(hp _).mass_eq_cardLaw_div, div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]

theorem independentSubsetVector_conditional_mass {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i)) (s : Fin m → Finset α)
    (hs : independentSubsetVectorMeasure p {u | ∀ i, (u i).card = (s i).card} ≠ 0) :
    independentSubsetVectorMeasure p {s} /
      independentSubsetVectorMeasure p {u | ∀ i, (u i).card = (s i).card} =
        ∏ i, (Nat.choose (Fintype.card α) (s i).card : ℝ≥0∞)⁻¹ := by
  rw [independentSubsetVector_exchangeable_factorization p hp, mul_comm,
    ENNReal.mul_div_cancel_right hs (measure_ne_top _ _)]

def collisionSetFeature (k i : ℕ) (B : CollisionBlock α k) : Finset α :=
  if i = 0 then B.word.toFinset else B.toCollisionMap.exempt

variable [Nonempty α]

def uniformSetFeatureLaw (k : ℕ) (hk : 0 < k) (i : ℕ) : PMF (Finset α) :=
  if i = 0 then uniformBlockSeenLaw α k hk else uniformBlockExemptLaw α k hk

theorem uniformSetFeatureLaw_exchangeable (k : ℕ) (hk : 0 < k) (i : ℕ) :
    SubsetExchangeable (uniformSetFeatureLaw (α := α) k hk i) := by
  by_cases hi : i = 0
  · simpa only [uniformSetFeatureLaw, if_pos hi] using uniformBlockSeenLaw_exchangeable (α := α) hk
  · simpa only [uniformSetFeatureLaw, if_neg hi] using uniformBlockExemptLaw_exchangeable (α := α) hk

theorem uniformBlockSetFeatures_law (k m : ℕ) (hk : 0 < k) :
    (iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)).map
      (fun ω (i : Fin m) => collisionSetFeature k i (ω i)) =
      independentSubsetVectorMeasure (fun i : Fin m => uniformSetFeatureLaw (α := α) k hk i) := by
  rw [iidStream_finiteFeatures_law]
  unfold independentSubsetVectorMeasure
  congr 1
  funext i
  congr 1
  by_cases hi : (i : ℕ) = 0
  · simp only [uniformSetFeatureLaw, if_pos hi, uniformBlockSeenLaw]
    congr 1
    funext B
    simp only [collisionSetFeature, if_pos hi]
  · simp only [uniformSetFeatureLaw, if_neg hi, uniformBlockExemptLaw]
    congr 1
    funext B
    simp only [collisionSetFeature, if_neg hi]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem oracle_uniformBlockSetFeatures_law (k m : ℕ) (hk : 0 < k) :
    (iidStream (PMF.uniformOfFintype α)).map
      (fun ω (i : Fin m) => collisionSetFeature k i (decodedBlocks k hk ω i)) =
      independentSubsetVectorMeasure (fun i : Fin m => uniformSetFeatureLaw (α := α) k hk i) := by
  have hf : Measurable (fun σ : ℕ → CollisionBlock α k =>
      fun i : Fin m => collisionSetFeature k i (σ i)) :=
    measurable_pi_lambda _ (fun i : Fin m =>
      (measurable_of_countable (collisionSetFeature (α := α) k i)).comp (measurable_pi_apply (i : ℕ)))
  have h := Measure.map_map hf (measurable_decodedBlocks hk)
    (μ := iidStream (PMF.uniformOfFintype α))
  rw [decodedBlocks_law, uniformBlockSetFeatures_law] at h
  exact h.symm

end ProbabilityPowering

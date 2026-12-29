import ProbabilityPowering.OracleIntersectionMoments
import ProbabilityPowering.PoissonZeroLimit

set_option autoImplicit false

/-! # The conditional zero-mass limit for decoded source blocks -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance oracleIntersectionZeroMeasurableSpace : MeasurableSpace (Finset α) := ⊤

theorem conditional_intersection_card_of_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (F : Ω → Fin m → Finset α) (hF : Measurable F)
    (p : Fin m → PMF (Finset α)) (hlaw : μ.map F = independentSubsetVectorMeasure p)
    (d : Fin m → ℕ) (z : ℕ) :
    μ.real {ω | (∀ i, (F ω i).card = d i) ∧ (subsetVectorIntersection (F ω)).card = z} /
      μ.real {ω | ∀ i, (F ω i).card = d i} =
    (independentSubsetVectorMeasure p).real
      {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = z} /
      (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} := by
  rw [← hlaw]
  simp only [measureReal_def, Measure.map_apply hF (Set.to_countable _).measurableSet,
    Set.preimage_setOf_eq]

def uniformOracleIntersectionCardProbability (n k m : ℕ) (hk : 0 < k)
    (d : Fin m → ℕ) (z : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real
    {ω | (∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i) ∧
      (subsetVectorIntersection (fun i : Fin m => collisionSetFeature k i
        (decodedBlocks k hk ω i))).card = z} /
  (iidStream (uniformSource n)).real
    {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i}

theorem uniformOracleIntersectionCardProbability_eq (n k m : ℕ) (hk : 0 < k)
    (d : Fin m → ℕ) (z : ℕ) :
    uniformOracleIntersectionCardProbability n k m hk d z =
    (independentSubsetVectorMeasure
      (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)).real
      {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = z} /
    (independentSubsetVectorMeasure
      (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)).real
      {s | ∀ i, (s i).card = d i} := by
  exact conditional_intersection_card_of_map (iidStream (uniformSource n))
    (fun ω (i : Fin m) => collisionSetFeature k i (decodedBlocks k hk ω i))
    (measurable_pi_lambda _ (fun i : Fin m =>
      (measurable_of_countable (collisionSetFeature (α := Fin (n + 1)) k i)).comp
        ((measurable_pi_apply (i : ℕ)).comp (measurable_decodedBlocks hk))))
    (fun i => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)
    (oracle_uniformBlockSetFeatures_law (α := Fin (n + 1)) k m hk) d z

theorem tendsto_uniformOracleIntersectionZero (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (hsize : ∀ n i, d n i ≤ n + 1)
    (hpos : ∀ᶠ n in atTop, (iidStream (uniformSource n))
      {ω | ∀ i : Fin k, (collisionSetFeature k i (decodedBlocks k (by omega) ω i)).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i))) :
    Tendsto (fun n => uniformOracleIntersectionCardProbability n k k (by omega) (d n) 0)
      atTop (𝓝 (Real.exp (-(∏ i, x i)))) := by
  let p := fun n (i : Fin k) => uniformSetFeatureLaw (α := Fin (n + 1)) k (by omega) i
  have hp : ∀ᶠ n in atTop, independentSubsetVectorMeasure (p n)
      {s | ∀ i, (s i).card = d n i} ≠ 0 := by
    filter_upwards [hpos] with n hn
    have hm : Measurable (fun ω (i : Fin k) =>
        collisionSetFeature k i (decodedBlocks k (by omega) ω i)) :=
      measurable_pi_lambda _ (fun i : Fin k =>
        (measurable_of_countable (collisionSetFeature (α := Fin (n + 1)) k i)).comp
          ((measurable_pi_apply (i : ℕ)).comp (measurable_decodedBlocks (by omega))))
    change independentSubsetVectorMeasure
      (fun i : Fin k => uniformSetFeatureLaw (α := Fin (n + 1)) k (by omega) i)
      {s | ∀ i, (s i).card = d n i} ≠ 0
    rw [← oracle_uniformBlockSetFeatures_law (α := Fin (n + 1)) k k (by omega),
      Measure.map_apply hm (Set.to_countable _).measurableSet]
    exact hn
  have h := tendsto_conditionalIntersectionZero k hk p
    (fun n i => uniformSetFeatureLaw_exchangeable (α := Fin (n + 1)) k (by omega) i)
    d hsize hp x hx hd
  convert h using 1
  funext n
  exact uniformOracleIntersectionCardProbability_eq n k k (by omega) (d n) 0

end ProbabilityPowering

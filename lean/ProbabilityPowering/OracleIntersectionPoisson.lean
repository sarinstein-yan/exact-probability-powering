import ProbabilityPowering.ConditionalPoissonLaw
import ProbabilityPowering.OracleIntersectionZero

set_option autoImplicit false

/-! # Conditional Poisson convergence on the original IID sample stream

The first subset is the first block's seen set; the remaining subsets are
the exemption sets of the later decoded blocks. No independence inside a
block between its winner and its exemption set is assumed.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

local instance oracleIntersectionPoissonMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem measurable_uniformOracleSetFeatures (n k m : ℕ) (hk : 0 < k) :
    Measurable (fun ω (i : Fin m) =>
      collisionSetFeature (α := Fin (n + 1)) k i (decodedBlocks k hk ω i)) :=
  measurable_pi_lambda _ (fun i : Fin m =>
    (measurable_of_countable (collisionSetFeature (α := Fin (n + 1)) k i)).comp
      ((measurable_pi_apply (i : ℕ)).comp (measurable_decodedBlocks hk)))

theorem uniformOracle_set_size_probability_eq (n k m : ℕ) (hk : 0 < k)
    (d : Fin m → ℕ) :
    iidStream (uniformSource n)
      {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i} =
    independentSubsetVectorMeasure
      (fun i : Fin m => uniformSetFeatureLaw (α := Fin (n + 1)) k hk i)
      {s | ∀ i, (s i).card = d i} := by
  rw [← oracle_uniformBlockSetFeatures_law (α := Fin (n + 1)) k m hk,
    Measure.map_apply (measurable_uniformOracleSetFeatures n k m hk)
      (Set.to_countable _).measurableSet]
  rfl

theorem tendsto_uniformOracleIntersectionPoint (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (hsize : ∀ n i, d n i ≤ n + 1)
    (hpos : ∀ᶠ n in atTop, (iidStream (uniformSource n))
      {ω | ∀ i : Fin k, (collisionSetFeature k i (decodedBlocks k (by omega) ω i)).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i)))
    (j : ℕ) :
    Tendsto (fun n => uniformOracleIntersectionCardProbability n k k (by omega) (d n) j)
      atTop (𝓝 (Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ))) := by
  let p := fun n (i : Fin k) => uniformSetFeatureLaw (α := Fin (n + 1)) k (by omega) i
  have hp : ∀ᶠ n in atTop, independentSubsetVectorMeasure (p n)
      {s | ∀ i, (s i).card = d n i} ≠ 0 := by
    filter_upwards [hpos] with n hn
    exact (uniformOracle_set_size_probability_eq n k k (by omega) (d n)) ▸ hn
  have h := tendsto_conditionalIntersectionPoint k hk p
    (fun n i => uniformSetFeatureLaw_exchangeable (α := Fin (n + 1)) k (by omega) i)
    d hsize hp x hx hd j
  convert h using 1
  funext n
  exact uniformOracleIntersectionCardProbability_eq n k k (by omega) (d n) j

def uniformOracleConditionalIntersectionLaw (n k m : ℕ) (hk : 0 < k)
    (d : Fin m → ℕ) : ProbabilityMeasure ℕ :=
  conditionalNatLaw (iidStream (uniformSource n))
    {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i}
    (fun ω => (subsetVectorIntersection (fun i : Fin m =>
      collisionSetFeature k i (decodedBlocks k hk ω i))).card)
    ((measurable_of_countable (fun s : Fin m → Finset (Fin (n + 1)) =>
      (subsetVectorIntersection s).card)).comp (measurable_uniformOracleSetFeatures n k m hk))

theorem uniformOracleConditionalIntersectionLaw_real_singleton
    (n k m : ℕ) (hk : 0 < k) (d : Fin m → ℕ)
    (hpos : iidStream (uniformSource n)
      {ω | ∀ i : Fin m, (collisionSetFeature k i (decodedBlocks k hk ω i)).card = d i} ≠ 0)
    (j : ℕ) :
    (uniformOracleConditionalIntersectionLaw n k m hk d : Measure ℕ).real {j} =
      uniformOracleIntersectionCardProbability n k m hk d j := by
  apply conditionalNatLaw_real_singleton _ _ _ _ _ hpos j
  exact (Set.to_countable {s : Fin m → Finset (Fin (n + 1)) |
    ∀ i, (s i).card = d i}).measurableSet.preimage
      (measurable_uniformOracleSetFeatures n k m hk)

theorem tendsto_uniformOracleConditionalIntersectionLaw (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (hsize : ∀ n i, d n i ≤ n + 1)
    (hpos : ∀ᶠ n in atTop, (iidStream (uniformSource n))
      {ω | ∀ i : Fin k, (collisionSetFeature k i (decodedBlocks k (by omega) ω i)).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i))) :
    Tendsto (fun n => uniformOracleConditionalIntersectionLaw n k k (by omega) (d n)) atTop
      (𝓝 (poissonProbabilityLaw ⟨∏ i, x i, Finset.prod_nonneg (fun i _ => (hx i).le)⟩)) := by
  apply nat_probability_tendsto_of_singletons
  intro j
  rw [poissonProbabilityLaw_real_singleton]
  have h := tendsto_uniformOracleIntersectionPoint k hk d hsize hpos x hx hd j
  apply h.congr'
  filter_upwards [hpos] with n hn
  exact (uniformOracleConditionalIntersectionLaw_real_singleton n k k (by omega) (d n) hn j).symm

end ProbabilityPowering

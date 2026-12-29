import ProbabilityPowering.SamplerCausality
import ProbabilityPowering.GroupTrial

set_option autoImplicit false

/-! # Conditioning, the infimum comparison, and the dictionary example

The comparison class permits arbitrary source-independent probability spaces
for internal randomness; infinite expected costs are not excluded.
-/

noncomputable section
universe u v
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

section Agreement
variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem agreement_conditional_probability (p : PMF α) {k : ℕ} (hk : 0 < k) (a : α) :
    iidStream p ({ω | ω 0 = a} ∩ {ω | groupConstantPrefix k ω}) /
        iidStream p {ω | groupConstantPrefix k ω} = powered p k hk a := by
  have he : ({ω : ℕ → α | ω 0 = a} ∩ {ω | groupConstantPrefix k ω}) =
      prefixEvent (List.replicate k a) := by
    ext ω
    rw [mem_group_replicate_prefix]
    constructor
    · rintro ⟨ha, hc⟩ i hi
      exact (hc i hi).trans ha
    · intro h
      exact ⟨h 0 hk, fun i hi => (h i hi).trans (h 0 hk).symm⟩
  rw [he, iidStream_prefixEvent, wordWeight_replicate, iidStream_groupConstantPrefix p hk,
    powered_apply]

theorem agreement_event_positive (p : PMF α) {k : ℕ} (hk : 0 < k) :
    0 < iidStream p {ω | groupConstantPrefix k ω} := by
  rw [iidStream_groupConstantPrefix p hk]
  exact powerSum_pos p k

end Agreement

section Infimum
variable (α : Type u) [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

structure UniversalSamplerModel (k : ℕ) (hk : 0 < k) where
  Seed : Type v
  measurableSeed : MeasurableSpace Seed
  seedLaw : @Measure Seed measurableSeed
  probability : @IsProbabilityMeasure Seed measurableSeed seedLaw
  algorithm : @CausalOracleAlgorithm Seed α measurableSeed _
  exactness : letI := measurableSeed; algorithm.UniversallyExact seedLaw k hk

variable {α}

def UniversalSamplerModel.expectedCalls {k : ℕ} {hk : 0 < k}
    (A : UniversalSamplerModel.{u,v} α k hk) (p : PMF α) : ℝ≥0∞ :=
  letI := A.measurableSeed
  A.algorithm.meanCalls A.seedLaw p

def collisionUniversalModel (k : ℕ) (hk : 0 < k) : UniversalSamplerModel.{u,v} α k hk where
  Seed := PUnit.{v+1}
  measurableSeed := ⊤
  seedLaw := Measure.dirac PUnit.unit
  probability := by infer_instance
  algorithm := by
    letI : MeasurableSpace PUnit.{v+1} := ⊤
    exact collisionSamplerAlgorithm PUnit k hk
  exactness := by
    letI : MeasurableSpace PUnit.{v+1} := ⊤
    exact collisionSamplerAlgorithm_universallyExact PUnit (Measure.dirac PUnit.unit) hk

theorem collisionUniversalModel_expectedCalls (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (collisionUniversalModel.{u,v} (α := α) k hk).expectedCalls p =
      ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p := by
  letI : MeasurableSpace PUnit.{v+1} := ⊤
  exact collisionSamplerAlgorithm_meanCalls PUnit (Measure.dirac PUnit.unit) p hk

def universalExpectedCosts (p : PMF α) (k : ℕ) (hk : 0 < k) : Set ℝ≥0∞ :=
  Set.range (fun A : UniversalSamplerModel.{u,v} α k hk => A.expectedCalls p)

theorem universalExpectedCosts_nonempty (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (universalExpectedCosts.{u,v} p k hk).Nonempty :=
  ⟨_, ⟨collisionUniversalModel k hk, rfl⟩⟩

theorem universalExpectedCosts_collision_member (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ∈
      universalExpectedCosts.{u,v} p k hk :=
  ⟨collisionUniversalModel k hk, collisionUniversalModel_expectedCalls p k hk⟩

variable [Nontrivial α]

theorem universalExpectedCosts_lower (p : PMF α) (k : ℕ) (hk : 0 < k)
    (c : ℝ≥0∞) (hc : c ∈ universalExpectedCosts.{u,v} p k hk) :
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≤ c := by
  obtain ⟨A, rfl⟩ := hc
  letI := A.measurableSeed
  letI := A.probability
  exact A.algorithm.universallyExact_meanCalls_ge_collision A.seedLaw hk A.exactness p

theorem universal_cost_infimum_chain (p : PMF α) {k : ℕ} (hk : 2 ≤ k) :
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≤
        sInf (universalExpectedCosts.{u,v} p k (by omega)) ∧
    sInf (universalExpectedCosts.{u,v} p k (by omega)) ≤
        (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ∧
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≤
        ENNReal.ofReal (coalescenceConstant k) *
          (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) := by
  exact ⟨le_sInf (fun c hc => universalExpectedCosts_lower p k (by omega) c hc),
    sInf_le (universalExpectedCosts_collision_member p k (by omega)),
    oracleCost_le_collision_mean p hk⟩

end Infimum

def oldExampleMap : CollisionMap (Fin 3) := ⟨0, {1}, by decide⟩
def freshExampleMap : CollisionMap (Fin 3) := ⟨1, {2}, by decide⟩

theorem changed_default_new_exception :
    let D := ExceptionMap.ofCollision oldExampleMap
    (D.update freshExampleMap).default = 1 ∧
    (D.update freshExampleMap).keys = {2} ∧
    (D.update freshExampleMap).eval 2 = 0 ∧ 2 ∉ D.keys := by
  decide

theorem old_key_scan_misses_exception :
    let D := ExceptionMap.ofCollision oldExampleMap
    D.keys ∩ freshExampleMap.exempt = ∅ ∧ (D.update freshExampleMap).keys ≠ ∅ := by
  decide

end ProbabilityPowering

import ProbabilityPowering.UniversalExactness
import ProbabilityPowering.CausalFiltration
import ProbabilityPowering.OracleCost
import ProbabilityPowering.UniversalCost

set_option autoImplicit false

/-! # The paper's actual sampler is a member of the general causal model -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α]

theorem sequentialBlocks_of_same_prefix {ω ω' : ℕ → α} {k n : ℕ}
    (hp : samples ω n = samples ω' n) (Bs : List (CollisionBlock α k))
    (hlen : (blockWords Bs).length ≤ n) (hs : sequentialBlocks ω Bs) :
    sequentialBlocks ω' Bs := by
  apply (sequentialBlocks_iff_prefix ω' Bs).mpr
  apply (mem_prefixEvent_iff _ _).mpr
  have hw := (mem_prefixEvent_iff _ _).mp ((sequentialBlocks_iff_prefix ω Bs).mp hs)
  rw [← samples_take ω' hlen, ← hp, samples_take ω hlen, hw]

theorem oracleCallTime_le_congr {ω ω' : ℕ → α} (k n : ℕ)
    (hp : samples ω n = samples ω' n) :
    oracleCallTime k ω ≤ n ↔ oracleCallTime k ω' ≤ n := by
  have hf (ω ω' : ℕ → α) (hp : samples ω n = samples ω' n)
      (ht : oracleCallTime k ω ≤ n) : oracleCallTime k ω' ≤ n := by
    obtain ⟨Bs, hne, hl, hs, hc⟩ := (oracleCallTime_le_iff_blocks k ω n).mp ht
    exact (oracleCallTime_le_iff_blocks k ω' n).mpr
      ⟨Bs, hne, hl, sequentialBlocks_of_same_prefix hp Bs hl hs, hc⟩
  exact ⟨hf ω ω' hp, hf ω' ω hp.symm⟩

theorem oracleCallTime_eq_of_same_prefix {ω ω' : ℕ → α} (k n : ℕ)
    (hp : samples ω n = samples ω' n) (ht : oracleCallTime k ω = n) :
    oracleCallTime k ω' = n := by
  have hle := (oracleCallTime_le_congr k n hp).mp ht.le
  cases hm : oracleCallTime k ω' with
  | top => exact False.elim (not_le_of_gt (ENat.coe_lt_top n) (hm ▸ hle))
  | coe m =>
    have hmn : m ≤ n := by rw [hm] at hle; exact WithTop.coe_le_coe.mp hle
    have hp' : samples ω m = samples ω' m := by
      rw [← samples_take ω hmn, ← samples_take ω' hmn, hp]
    have hback := (oracleCallTime_le_congr k m hp').mpr hm.le
    rw [ht] at hback
    have hnm : n ≤ m := by exact_mod_cast hback
    exact congrArg (fun j : ℕ => (j : WithTop ℕ)) (Nat.le_antisymm hmn hnm)

theorem oracleOutput_eq_of_completed_blocks {k : ℕ} (hk : 0 < k) (ω : ℕ → α)
    (Bs : List (CollisionBlock α k)) (hne : Bs ≠ []) (hs : sequentialBlocks ω Bs)
    (a : α) (hc : ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = a) :
    oracleOutput k hk ω = a := by
  change cftpOutput (decodedBlocks k hk ω) = a
  apply cftpOutput_eq_of_event
  have hpos : 0 < Bs.length := List.length_pos_iff.mpr hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  change Bs.length = m + 1 at hm
  apply mem_iUnion.mpr
  refine ⟨m, ?_⟩
  change ∀ x, CollisionMap.backward
    ((samples (decodedBlocks k hk ω) (m + 1)).map CollisionBlock.toCollisionMap) x = a
  rw [← hm, decodedBlocks_samples_of_sequential hk ω Bs hs]
  exact hc

theorem oracle_stopped_causal {k : ℕ} (hk : 0 < k) (ω ω' : ℕ → α) (n : ℕ) (a : α)
    (hp : samples ω n = samples ω' n) :
    (oracleCallTime k ω = n ∧ oracleOutput k hk ω = a) ↔
      (oracleCallTime k ω' = n ∧ oracleOutput k hk ω' = a) := by
  have hf (ω ω' : ℕ → α) (hp : samples ω n = samples ω' n)
      (ht : oracleCallTime k ω = n) (ho : oracleOutput k hk ω = a) :
      oracleCallTime k ω' = n ∧ oracleOutput k hk ω' = a := by
    refine ⟨oracleCallTime_eq_of_same_prefix k n hp ht, ?_⟩
    obtain ⟨Bs, hne, hl, hs, y, hy⟩ := (oracleCallTime_le_iff_blocks k ω n).mp ht.le
    have ho₁ := oracleOutput_eq_of_completed_blocks hk ω Bs hne hs y hy
    have ho₂ := oracleOutput_eq_of_completed_blocks hk ω' Bs hne
      (sequentialBlocks_of_same_prefix hp Bs hl hs) y hy
    exact ho₂.trans (ho₁.symm.trans ho)
  exact ⟨fun h => hf ω ω' hp h.1 h.2, fun h => hf ω' ω hp.symm h.1 h.2⟩

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurable_oracleCallTime (k : ℕ) :
    @Measurable (ℕ → α) ℕ∞ _ ENat.instMeasurableSpace (oracleCallTime k) := by
  apply ENat.measurable_iff.mpr
  intro n
  exact measurableSet_of_filtration ((oracleCallTime_isStoppingTime k).measurableSet_eq n)

variable (Seed : Type*) [MeasurableSpace Seed]

/-- The existing sampler and its inclusive raw call count, ignoring the extra seed. -/
def collisionSamplerAlgorithm (k : ℕ) (hk : 0 < k) : CausalOracleAlgorithm Seed α where
  callTime z := oracleCallTime k z.2
  output z := oracleOutput k hk z.2
  measurable_callTime := (measurable_oracleCallTime k).comp measurable_snd
  measurable_output := (measurable_oracleOutput hk).comp measurable_snd
  stopped_causal _ ω ω' n a hp := oracle_stopped_causal hk ω ω' n a hp

variable (ν : Measure Seed) [IsProbabilityMeasure ν]

theorem collisionSamplerAlgorithm_universallyExact {k : ℕ} (hk : 0 < k) :
    (collisionSamplerAlgorithm (α := α) Seed k hk).UniversallyExact ν k hk := by
  intro p
  constructor
  · exact (measurePreserving_snd (μ := ν) (ν := iidStream p)).quasiMeasurePreserving.ae
      (iidStream_ae_oracleCallTime_finite p hk)
  · intro a
    have hE : MeasurableSet {ω : ℕ → α | oracleOutput k hk ω = a} :=
      (measurableSet_singleton a).preimage (measurable_oracleOutput hk)
    change (ν.prod (iidStream p)) (Prod.snd ⁻¹' {ω | oracleOutput k hk ω = a}) = _
    rw [← Measure.map_apply measurable_snd hE,
      (measurePreserving_snd (μ := ν) (ν := iidStream p)).map_eq,
      oracleOutput_probability]
    exact (powered_apply p k hk a).symm

theorem collisionSamplerAlgorithm_meanCalls (p : PMF α) {k : ℕ} (hk : 0 < k) :
    (collisionSamplerAlgorithm (α := α) Seed k hk).meanCalls ν p =
      ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p := by
  have hm : Measurable (fun z : Seed × (ℕ → α) => ENat.toENNReal (oracleCallTime k z.2)) :=
    (measurable_stoppingTimeENNReal (oracleCallTime_isStoppingTime k)).comp measurable_snd
  change (∫⁻ z : Seed × (ℕ → α), ENat.toENNReal (oracleCallTime k z.2)
    ∂ν.prod (iidStream p)) = _
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

end ProbabilityPowering

import ProbabilityPowering.CausalOracle

set_option autoImplicit false

/-! # The filtration retaining the seed and exactly the observed samples -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {Seed α : Type*} [MeasurableSpace Seed] [MeasurableSpace α]

namespace CausalOracleAlgorithm

variable (A : CausalOracleAlgorithm Seed α)

theorem callTime_le_congr (s : Seed) (ω ω' : ℕ → α) (n : ℕ)
    (hp : samples ω n = samples ω' n) :
    A.callTime (s, ω) ≤ n ↔ A.callTime (s, ω') ≤ n := by
  have hforward (ω ω' : ℕ → α) (hp : samples ω n = samples ω' n)
      (ht : A.callTime (s, ω) ≤ n) : A.callTime (s, ω') ≤ n := by
    cases hm : A.callTime (s, ω) with
    | top => rw [hm] at ht; exact False.elim (not_le_of_gt (ENat.coe_lt_top n) ht)
    | coe m =>
      have hmn : m ≤ n := by rw [hm] at ht; exact_mod_cast ht
      have he : samples ω m = samples ω' m := by
        rw [← samples_take ω hmn, ← samples_take ω' hmn, hp]
      have hevent := (A.stopped_causal s ω ω' m (A.output (s, ω)) he).mp ⟨hm, rfl⟩
      rw [hevent.1]
      exact_mod_cast hmn
  exact ⟨hforward ω ω' hp, hforward ω' ω hp.symm⟩

end CausalOracleAlgorithm

variable [Countable α] [MeasurableSingletonClass α]

local instance causalFiltrationListMeasurable : MeasurableSpace (List α) := ⊤

def seedSampleFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Seed × (ℕ → α))) where
  seq n := MeasurableSpace.comap (fun z : Seed × (ℕ → α) => (z.1, samples z.2 n))
    inferInstance
  mono' := by
    intro m n hmn
    have he : (fun z : Seed × (ℕ → α) => (z.1, samples z.2 m)) =
        (fun y : Seed × List α => (y.1, y.2.take m)) ∘
          (fun z : Seed × (ℕ → α) => (z.1, samples z.2 n)) := by
      funext z
      exact congrArg (fun w => (z.1, w)) (samples_take z.2 hmn).symm
    have hm : Measurable (fun y : Seed × List α => (y.1, y.2.take m)) :=
      measurable_fst.prodMk ((measurable_of_countable (List.take m)).comp measurable_snd)
    dsimp only
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  le' n := (measurable_fst.prodMk ((measurable_samples_top n).comp measurable_snd)).comap_le

namespace CausalOracleAlgorithm

variable (A : CausalOracleAlgorithm Seed α)

omit [MeasurableSingletonClass α] in
theorem measurable_callTime_extension (a : α) :
    @Measurable (Seed × List α) ℕ∞ _ ENat.instMeasurableSpace
      (fun y => A.callTime (y.1, extendWord y.2 a)) := by
  apply measurable_from_prod_countable_left
  intro w
  change @Measurable Seed ℕ∞ _ ENat.instMeasurableSpace
    (fun s => A.callTime (s, extendWord w a))
  exact A.measurable_callTime.comp (measurable_id.prodMk measurable_const)

/-- The entire random seed is available at time zero, but no future sample is. -/
theorem callTime_isStoppingTime (a : α) :
    IsStoppingTime (seedSampleFiltration (Seed := Seed) (α := α)) A.callTime := by
  intro n
  let E : Set (Seed × List α) := {y | A.callTime (y.1, extendWord y.2 a) ≤ n}
  have hS : @MeasurableSet ℕ∞ ENat.instMeasurableSpace {t | t ≤ (n : ℕ∞)} :=
    (Set.to_countable _).measurableSet
  have hE : MeasurableSet E := hS.preimage (A.measurable_callTime_extension a)
  have he : {z : Seed × (ℕ → α) | A.callTime z ≤ n} =
      (fun z => (z.1, samples z.2 n)) ⁻¹' E := by
    ext z
    apply A.callTime_le_congr z.1 z.2 (extendWord (samples z.2 n) a) n
    have hh := samples_extendWord (samples z.2 n) a
    rw [samples_length] at hh
    exact hh.symm
  change MeasurableSet[MeasurableSpace.comap
    (fun z : Seed × (ℕ → α) => (z.1, samples z.2 n)) inferInstance]
      {z | A.callTime z ≤ n}
  rw [he]
  exact ⟨E, hE, rfl⟩

end CausalOracleAlgorithm

end ProbabilityPowering

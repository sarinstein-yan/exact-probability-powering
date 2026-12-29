import ProbabilityPowering.CollisionTime

set_option autoImplicit false

/-! # General source-independent causal randomized oracle algorithms

The seed space is arbitrary. The model imposes only measurability and
causality of stopping and returning after a finite observed prefix. -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {Seed α : Type*}

/-- Extend a finite word without consulting a source distribution. -/
def extendWord (w : List α) (a : α) (n : ℕ) : α :=
  if hn : n < w.length then w[n] else a

theorem extendWord_mem_prefixEvent (w : List α) (a : α) :
    extendWord w a ∈ prefixEvent w := by
  intro n hn
  simp only [extendWord, dif_pos hn]

theorem samples_extendWord (w : List α) (a : α) :
    samples (extendWord w a) w.length = w :=
  (mem_prefixEvent_iff _ w).mp (extendWord_mem_prefixEvent w a)

variable [MeasurableSpace Seed] [MeasurableSpace α]

/-- One algorithm, with no source-law parameter or restriction on the seed.
The output on nontermination may be any measurable value. -/
structure CausalOracleAlgorithm (Seed α : Type*) [MeasurableSpace Seed] [MeasurableSpace α] where
  callTime : Seed × (ℕ → α) → ℕ∞
  output : Seed × (ℕ → α) → α
  measurable_callTime : @Measurable _ ℕ∞ _ ENat.instMeasurableSpace callTime
  measurable_output : Measurable output
  stopped_causal : ∀ (s : Seed) (ω ω' : ℕ → α) (n : ℕ) (a : α),
    samples ω n = samples ω' n →
      (callTime (s, ω) = n ∧ output (s, ω) = a ↔
        callTime (s, ω') = n ∧ output (s, ω') = a)

namespace CausalOracleAlgorithm

variable (A : CausalOracleAlgorithm Seed α)

/-- The seed section for stopping on exactly w and returning a. -/
def seedTranscript (w : List α) (a : α) : Set Seed :=
  {s | A.callTime (s, extendWord w a) = w.length ∧ A.output (s, extendWord w a) = a}

/-- A stopped transcript on the original seed and sample stream. -/
def transcript (w : List α) (a : α) : Set (Seed × (ℕ → α)) :=
  {z | z.2 ∈ prefixEvent w ∧ A.callTime z = w.length ∧ A.output z = a}

theorem transcript_eq_prod (w : List α) (a : α) :
    A.transcript w a = A.seedTranscript w a ×ˢ prefixEvent w := by
  ext z
  change (z.2 ∈ prefixEvent w ∧ A.callTime z = w.length ∧ A.output z = a) ↔
    (A.callTime (z.1, extendWord w a) = w.length ∧ A.output (z.1, extendWord w a) = a) ∧
      z.2 ∈ prefixEvent w
  constructor
  · rintro ⟨hp, ht, ho⟩
    exact ⟨(A.stopped_causal z.1 z.2 (extendWord w a) w.length a
      (((mem_prefixEvent_iff _ w).mp hp).trans (samples_extendWord w a).symm)).mp ⟨ht, ho⟩, hp⟩
  · rintro ⟨hs, hp⟩
    exact ⟨hp, (A.stopped_causal z.1 z.2 (extendWord w a) w.length a
      (((mem_prefixEvent_iff _ w).mp hp).trans (samples_extendWord w a).symm)).mpr hs⟩

theorem seedTranscript_extension_invariant (w : List α) (a b : α) :
    A.seedTranscript w a =
      {s | A.callTime (s, extendWord w b) = w.length ∧ A.output (s, extendWord w b) = a} := by
  ext s
  exact A.stopped_causal s (extendWord w a) (extendWord w b) w.length a
    ((samples_extendWord w a).trans (samples_extendWord w b).symm)

theorem transcript_disjoint (a : α) :
    Pairwise (fun w v : List α => Disjoint (A.transcript w a) (A.transcript v a)) := by
  intro w v hwv
  apply Set.disjoint_left.mpr
  intro z hw hv
  have hlen : w.length = v.length := by exact_mod_cast hw.2.1.symm.trans hv.2.1
  have hew := (mem_prefixEvent_iff z.2 w).mp hw.1
  have hev := (mem_prefixEvent_iff z.2 v).mp hv.1
  rw [hlen] at hew
  exact hwv (hew.symm.trans hev)

theorem transcript_union (a : α) :
    (⋃ w : List α, A.transcript w a) = {z | A.callTime z ≠ ⊤ ∧ A.output z = a} := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp hz
    exact ⟨by rw [hw.2.1]; exact ENat.coe_ne_top _, hw.2.2⟩
  · rintro ⟨ht, ha⟩
    cases hn : A.callTime z with
    | top => exact False.elim (ht hn)
    | coe n =>
      apply mem_iUnion.mpr
      refine ⟨samples z.2 n, ?_, ?_, ha⟩
      · apply (mem_prefixEvent_iff _ _).mpr
        rw [samples_length]
      · simpa only [samples_length] using hn

variable [MeasurableSingletonClass α]

theorem measurableSet_seedTranscript (w : List α) (a : α) :
    MeasurableSet (A.seedTranscript w a) := by
  have hm : Measurable (fun s : Seed => (s, extendWord w a)) :=
    measurable_id.prodMk measurable_const
  exact (measurableSet_eq_fun (A.measurable_callTime.comp hm) measurable_const).inter
    ((measurableSet_singleton a).preimage (A.measurable_output.comp hm))

theorem measurableSet_transcript (w : List α) (a : α) :
    MeasurableSet (A.transcript w a) := by
  rw [A.transcript_eq_prod]
  exact (A.measurableSet_seedTranscript w a).prod (measurableSet_prefixEvent w)

/-- Its source independence is visible in its arguments. -/
def transcriptCoefficient (ν : Measure Seed) (w : List α) (a : α) : ℝ≥0∞ :=
  ν (A.seedTranscript w a)

end CausalOracleAlgorithm

def randomizedOracleLaw (ν : Measure Seed) [MeasurableSingletonClass α] (p : PMF α) :
    Measure (Seed × (ℕ → α)) := ν.prod (iidStream p)

instance (ν : Measure Seed) [IsProbabilityMeasure ν] [MeasurableSingletonClass α] (p : PMF α) :
    IsProbabilityMeasure (randomizedOracleLaw ν p) :=
  inferInstanceAs (IsProbabilityMeasure (ν.prod (iidStream p)))

namespace CausalOracleAlgorithm

variable [MeasurableSingletonClass α] (A : CausalOracleAlgorithm Seed α)
  (ν : Measure Seed) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem transcript_probability (p : PMF α) (w : List α) (a : α) :
    randomizedOracleLaw ν p (A.transcript w a) =
      A.transcriptCoefficient ν w a * wordWeight p w := by
  rw [A.transcript_eq_prod, randomizedOracleLaw, Measure.prod_prod, iidStream_prefixEvent]
  rfl

omit [MeasurableSingletonClass α] in
theorem transcriptCoefficient_le_one (w : List α) (a : α) :
    A.transcriptCoefficient ν w a ≤ 1 := prob_le_one

omit [IsProbabilityMeasure ν] in
theorem transcript_probability_le_output (p : PMF α) (w : List α) (a : α) :
    A.transcriptCoefficient ν w a * wordWeight p w ≤
      randomizedOracleLaw ν p {z | A.output z = a} := by
  rw [← A.transcript_probability ν p w a]
  exact measure_mono (fun _ hz => hz.2.2)

end CausalOracleAlgorithm

end ProbabilityPowering

import ProbabilityPowering.CausalOracle

set_option autoImplicit false

/-! # Countable stopped-transcript decompositions for a general oracle algorithm -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

variable {Seed α : Type*} [MeasurableSpace Seed] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Countable α]

namespace CausalOracleAlgorithm

variable (A : CausalOracleAlgorithm Seed α) (ν : Measure Seed)

theorem finite_output_probability (p : PMF α) (a : α) :
    randomizedOracleLaw ν p {z | A.callTime z ≠ ⊤ ∧ A.output z = a} =
      ∑' w : List α, A.transcriptCoefficient ν w a * wordWeight p w := by
  rw [← A.transcript_union a, measure_iUnion (A.transcript_disjoint a)
    (fun w => A.measurableSet_transcript w a)]
  exact tsum_congr (fun w => A.transcript_probability ν p w a)

theorem output_probability_eq_transcripts (p : PMF α) (a : α)
    (hfin : ∀ᵐ z ∂randomizedOracleLaw ν p, A.callTime z ≠ ⊤) :
    randomizedOracleLaw ν p {z | A.output z = a} =
      ∑' w : List α, A.transcriptCoefficient ν w a * wordWeight p w := by
  rw [← A.finite_output_probability ν p a]
  apply measure_congr
  apply eventuallyEq_set.mpr
  filter_upwards [hfin] with z hz
  exact (and_iff_right hz).symm

variable [DecidableEq α]

/-- Count at the reported stopping index; its infinite-time fallback is used
only outside the termination event. -/
def returnedCount (z : Seed × (ℕ → α)) : ℕ :=
  (samples z.2 (A.callTime z).toNat).count (A.output z)

def insufficientObservations (k : ℕ) : Set (Seed × (ℕ → α)) :=
  {z | A.callTime z ≠ ⊤ ∧ A.returnedCount z < k}

omit [MeasurableSingletonClass α] [Countable α] in
theorem returnedCount_of_mem_transcript {z : Seed × (ℕ → α)}
    {w : List α} {a : α} (hz : z ∈ A.transcript w a) :
    A.returnedCount z = w.count a := by
  rw [returnedCount, hz.2.1, ENat.toNat_coe, hz.2.2, (mem_prefixEvent_iff z.2 w).mp hz.1]

omit [MeasurableSingletonClass α] [Countable α] in
theorem insufficientObservations_eq_union (k : ℕ) :
    A.insufficientObservations k =
      ⋃ a : α, ⋃ w : List α, ⋃ (_ : w.count a < k), A.transcript w a := by
  ext z
  constructor
  · rintro ⟨ht, hc⟩
    cases hn : A.callTime z with
    | top => exact False.elim (ht hn)
    | coe n =>
      have hcount : (samples z.2 n).count (A.output z) < k := by
        simpa only [returnedCount, hn, ENat.toNat_coe] using hc
      refine mem_iUnion.mpr ⟨A.output z, mem_iUnion.mpr
        ⟨samples z.2 n, mem_iUnion.mpr ⟨hcount, ?_⟩⟩⟩
      refine ⟨?_, ?_, rfl⟩
      · apply (mem_prefixEvent_iff _ _).mpr
        rw [samples_length]
      · simpa only [samples_length] using hn
  · intro hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp ha
    obtain ⟨hc, ht⟩ := mem_iUnion.mp hw
    refine ⟨?_, ?_⟩
    · rw [ht.2.1]
      exact ENat.coe_ne_top _
    · rw [A.returnedCount_of_mem_transcript ht]
      exact hc

theorem measurableSet_insufficientObservations (k : ℕ) :
    MeasurableSet (A.insufficientObservations k) := by
  rw [A.insufficientObservations_eq_union k]
  exact MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun w =>
    MeasurableSet.iUnion (fun _ => A.measurableSet_transcript w a)))

theorem insufficientObservations_probability_zero (p : PMF α) (k : ℕ)
    (hc : ∀ (w : List α) (a : α), w.count a < k → A.transcriptCoefficient ν w a = 0) :
    randomizedOracleLaw ν p (A.insufficientObservations k) = 0 := by
  rw [A.insufficientObservations_eq_union k]
  apply measure_iUnion_null_iff.mpr
  intro a
  apply measure_iUnion_null_iff.mpr
  intro w
  apply measure_iUnion_null_iff.mpr
  intro hw
  rw [A.transcript_probability ν p w a, hc w a hw, zero_mul]

/-- A generic consequence of vanishing short transcripts. Universal exactness
will be used separately to prove the coefficient premise for all source laws. -/
theorem returnedCount_ae_ge_of_coefficients (p : PMF α) (k : ℕ)
    (hfin : ∀ᵐ z ∂randomizedOracleLaw ν p, A.callTime z ≠ ⊤)
    (hc : ∀ (w : List α) (a : α), w.count a < k → A.transcriptCoefficient ν w a = 0) :
    ∀ᵐ z ∂randomizedOracleLaw ν p, k ≤ A.returnedCount z := by
  have hzero := A.insufficientObservations_probability_zero ν p k hc
  have hgood := measure_eq_zero_iff_ae_notMem.mp hzero
  filter_upwards [hfin, hgood] with z ht hz
  exact not_lt.mp (fun hlt => hz ⟨ht, hlt⟩)

omit [MeasurableSingletonClass α] [Countable α] in
theorem collisionTime_le_callTime_of_count {z : Seed × (ℕ → α)} (k : ℕ)
    (hc : k ≤ A.returnedCount z) : collisionTime k z.2 ≤ A.callTime z := by
  cases hn : A.callTime z with
  | top => exact le_top
  | coe n =>
    apply (collisionTime_le_iff z.2 k n).mpr
    refine ⟨A.output z, ?_⟩
    simpa only [returnedCount, hn, ENat.toNat_coe] using hc

end CausalOracleAlgorithm

end ProbabilityPowering

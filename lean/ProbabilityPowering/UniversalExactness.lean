import ProbabilityPowering.TranscriptDecomposition
import ProbabilityPowering.RareLabelSource
import ProbabilityPowering.RareTranscriptLimit

set_option autoImplicit false

/-! # Universal powered exactness forces k observations of the returned label -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {Seed α : Type*} [MeasurableSpace Seed] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Countable α] [DecidableEq α]

namespace CausalOracleAlgorithm

variable (A : CausalOracleAlgorithm Seed α) (ν : Measure Seed)

/-- The same algorithm and the same seed law must work for every source PMF.
Termination is required, but finite expected cost is not assumed. -/
def UniversallyExact (k : ℕ) (hk : 0 < k) : Prop :=
  ∀ p : PMF α,
    (∀ᵐ z ∂randomizedOracleLaw ν p, A.callTime z ≠ ⊤) ∧
      ∀ a : α, randomizedOracleLaw ν p {z | A.output z = a} = powered p k hk a

variable [IsProbabilityMeasure ν] [Nontrivial α]

omit [Countable α] in
theorem short_transcript_coefficient_zero {k : ℕ} (hk : 0 < k)
    (hU : A.UniversallyExact ν k hk) (w : List α) (a : α) (hr : w.count a < k) :
    A.transcriptCoefficient ν w a = 0 := by
  obtain ⟨h, ha, hsupport⟩ := exists_outside_source w a
  let d : ℝ := wordWeight (mass h) (w.filter (fun b => b ≠ a))
  have hd : 0 < d := by
    apply wordWeight_real_pos
    intro b hb
    have hh := List.mem_filter.mp hb
    have hbne : b ≠ a := by simpa using hh.2
    exact ENNReal.toReal_pos (hsupport b hh.1 hbne) (h.apply_ne_top b)
  have hzero : (A.transcriptCoefficient ν w a).toReal = 0 := by
    apply rare_transcript_coefficient_zero (m := w.length - w.count a)
      ENNReal.toReal_nonneg hd (realPowerSum_pos h hk) hr
    intro ε hε0 hε1
    let e : ℝ≥0 := ⟨ε, hε0.le⟩
    have he : e ≤ 1 := hε1.le
    let pε := rareLabelSource a h e he
    have ht := A.transcript_probability_le_output ν pε w a
    rw [(hU pε).2 a] at ht
    have hreal := ENNReal.toReal_mono ((powered pε k hk).apply_ne_top a) ht
    rw [ENNReal.toReal_mul] at hreal
    change (A.transcriptCoefficient ν w a).toReal * (wordWeight pε w).toReal ≤
      mass (powered pε k hk) a at hreal
    dsimp only [pε] at hreal
    rw [rareLabelSource_wordWeight a h ha e he w, mass_powered_rareLabelSource a h ha e he hk]
      at hreal
    calc
      _ = (A.transcriptCoefficient ν w a).toReal *
          (ε ^ w.count a * (1 - ε) ^ (w.length - w.count a) * d) := by ring
      _ ≤ _ := hreal
  have hfin : A.transcriptCoefficient ν w a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (A.transcriptCoefficient_le_one ν w a)
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hfin

/-- The exceptional null set may depend on p, exactly as in the manuscript. -/
theorem universallyExact_returnedCount_ae_ge {k : ℕ} (hk : 0 < k)
    (hU : A.UniversallyExact ν k hk) (p : PMF α) :
    ∀ᵐ z ∂randomizedOracleLaw ν p, k ≤ A.returnedCount z :=
  A.returnedCount_ae_ge_of_coefficients ν p k (hU p).1
    (A.short_transcript_coefficient_zero ν hk hU)

/-- The comparison is pathwise on the same original sample stream. -/
theorem universallyExact_callTime_ae_ge_collision {k : ℕ} (hk : 0 < k)
    (hU : A.UniversallyExact ν k hk) (p : PMF α) :
    ∀ᵐ z ∂randomizedOracleLaw ν p, collisionTime k z.2 ≤ A.callTime z := by
  filter_upwards [A.universallyExact_returnedCount_ae_ge ν hk hU p] with z hz
  exact A.collisionTime_le_callTime_of_count k hz

end CausalOracleAlgorithm

end ProbabilityPowering

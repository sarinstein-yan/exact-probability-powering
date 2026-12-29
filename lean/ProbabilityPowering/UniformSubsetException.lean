import ProbabilityPowering.IIDRelationBound
import ProbabilityPowering.UniformExemptionBound

set_option autoImplicit false

/-! # The exceptional full-exemption event has vanishing probability -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

local instance exceptionSubsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

def uniformSubsetExceptionEvent (n : ℕ) : Set (ℕ → Fin (n + 1)) :=
  {ω | (oracleSeenExemptPair 2 (by decide) ω).1 ⊆ (oracleSeenExemptPair 2 (by decide) ω).2}

theorem measurableSet_uniformSubsetExceptionEvent (n : ℕ) :
    MeasurableSet (uniformSubsetExceptionEvent n) :=
  ((Set.to_countable {st : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) | st.1 ⊆ st.2}).measurableSet).preimage
    (measurable_oracleSeenExemptPair (by decide : 0 < 2))

/-- The first winner is an anchor in the first seen set, independent of the second block. -/
theorem uniformSubsetExceptionEvent_probability_le (n : ℕ) :
    iidStream (uniformSource n) (uniformSubsetExceptionEvent n) ≤
      ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1)) := by
  let r := collisionBlockLaw (uniformSource n) 2 (by decide)
  let R : CollisionBlock (Fin (n + 1)) 2 → CollisionBlock (Fin (n + 1)) 2 → Prop :=
    fun B C => B.word.toFinset ⊆ C.toCollisionMap.exempt
  have hR (B : CollisionBlock (Fin (n + 1)) 2) :
      r.toMeasure {C | R B C} ≤ ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1)) := by
    apply le_trans (measure_mono ?_) (uniformBlock_exempt_probability_le n B.winner)
    intro C hC
    apply hC
    simp [CollisionBlock.word]
  have hp := iidStream_relation_probability_le r R
    (ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1))) hR
  let E : Set (ℕ → CollisionBlock (Fin (n + 1)) 2) := {σ | R (σ 0) (σ 1)}
  have hE : MeasurableSet E := by
    change MeasurableSet ((fun σ : ℕ → CollisionBlock (Fin (n + 1)) 2 => (σ 0, σ 1)) ⁻¹'
      {BC | R BC.1 BC.2})
    exact ((Set.to_countable _).measurableSet).preimage
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  change iidStream (uniformSource n) (decodedBlocks 2 (by decide) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_decodedBlocks (by decide : 0 < 2)) hE, decodedBlocks_law]
  exact hp

def uniformSubsetExceptionProbability (n : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real (uniformSubsetExceptionEvent n)

theorem uniformSubsetExceptionProbability_le (n : ℕ) :
    uniformSubsetExceptionProbability n ≤ 2 / Real.sqrt ((n : ℝ) + 1) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (uniformSubsetExceptionEvent_probability_le n)

theorem tendsto_uniformSubsetExceptionProbability :
    Tendsto uniformSubsetExceptionProbability atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg) uniformSubsetExceptionProbability_le
    (tendsto_uniformSquare_argument 2)

end ProbabilityPowering

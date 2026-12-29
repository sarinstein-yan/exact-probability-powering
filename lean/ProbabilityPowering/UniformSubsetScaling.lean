import ProbabilityPowering.WeakTranslation
import ProbabilityPowering.UniformRayleighLaw
import ProbabilityPowering.UniformSubsetOracle

set_option autoImplicit false

/-! # Rayleigh limits of the actual uniform seen and exemption cardinalities -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped ENNReal Topology Classical

/-- The normalized actual block length with a fixed real offset. -/
def uniformBlockOffsetLaw (r : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map
      (fun B => ((B.word.length : ℝ) - r) / Real.sqrt ((n : ℝ) + 1)),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

theorem uniformBlockOffsetLaw_eq_translation (r : ℝ) (n : ℕ) :
    uniformBlockOffsetLaw r n =
      translatedProbability (uniformCollisionLaw n) (r / Real.sqrt ((n : ℝ) + 1)) := by
  let f : CollisionBlock (Fin (n + 1)) 2 → ℝ :=
    fun B => ((B.word.length : ℝ) - r) / Real.sqrt ((n : ℝ) + 1)
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable (fun x : ℝ => x - r / Real.sqrt ((n : ℝ) + 1)) := by fun_prop
  apply Subtype.ext
  change (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map f =
    ((iidStream (uniformSource n)).map (uniformCollisionIndex n)).map
      (fun x => x - r / Real.sqrt ((n : ℝ) + 1))
  rw [← readCollisionBlock_law (uniformSource n) (by decide),
    Measure.map_map hf (measurable_readCollisionBlock (by decide)),
    Measure.map_map hg (measurable_uniformCollisionIndex n)]
  apply Measure.map_congr
  filter_upwards [iidStream_ae_collisionBlock (uniformSource n) (by decide : 0 < 2)] with ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock 2 (by decide) ω) ω
    (readCollisionBlock_mem_prefix (by decide) ω hω)
  dsimp only [Function.comp_def]
  unfold uniformCollisionIndex
  rw [ht]
  change ((↑(readCollisionBlock 2 (by decide) ω).word.length : ℝ) - r) /
      Real.sqrt ((n : ℝ) + 1) =
    ((readCollisionBlock 2 (by decide) ω).word.length : ℝ≥0∞).toReal /
      Real.sqrt ((n : ℝ) + 1) - r / Real.sqrt ((n : ℝ) + 1)
  rw [ENNReal.toReal_natCast, sub_div]

theorem tendsto_uniformBlockOffsetLaw (r : ℝ) :
    Tendsto (uniformBlockOffsetLaw r) atTop (𝓝 rayleighLaw) := by
  have he : uniformBlockOffsetLaw r = fun n =>
      translatedProbability (uniformCollisionLaw n) (r / Real.sqrt ((n : ℝ) + 1)) :=
    funext (uniformBlockOffsetLaw_eq_translation r)
  rw [he]
  exact tendsto_translatedProbability_zero tendsto_uniformCollisionLaw (tendsto_uniformSquare_argument r)

def uniformSeenSizeLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map
      (fun B => (B.word.toFinset.card : ℝ) / Real.sqrt ((n : ℝ) + 1)),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def uniformExemptSizeLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map
      (fun B => (B.toCollisionMap.exempt.card : ℝ) / Real.sqrt ((n : ℝ) + 1)),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

theorem uniformSeenSizeLaw_eq_offset (n : ℕ) :
    uniformSeenSizeLaw n = uniformBlockOffsetLaw 1 n := by
  apply Subtype.ext
  change (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map _ =
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map _
  apply Measure.map_congr
  exact Filter.Eventually.of_forall (fun B => by
    have hb := B.k_le_length
    dsimp only
    rw [B.square_seen_card, Nat.cast_sub (by omega : 1 ≤ B.word.length), Nat.cast_one])

theorem uniformExemptSizeLaw_eq_offset (n : ℕ) :
    uniformExemptSizeLaw n = uniformBlockOffsetLaw 2 n := by
  apply Subtype.ext
  change (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map _ =
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map _
  apply Measure.map_congr
  exact Filter.Eventually.of_forall (fun B => by
    dsimp only
    rw [B.square_exempt_card, Nat.cast_sub B.k_le_length, Nat.cast_ofNat])

theorem tendsto_uniformSeenSizeLaw : Tendsto uniformSeenSizeLaw atTop (𝓝 rayleighLaw) := by
  rw [show uniformSeenSizeLaw = uniformBlockOffsetLaw 1 from funext uniformSeenSizeLaw_eq_offset]
  exact tendsto_uniformBlockOffsetLaw 1

theorem tendsto_uniformExemptSizeLaw : Tendsto uniformExemptSizeLaw atTop (𝓝 rayleighLaw) := by
  rw [show uniformExemptSizeLaw = uniformBlockOffsetLaw 2 from funext uniformExemptSizeLaw_eq_offset]
  exact tendsto_uniformBlockOffsetLaw 2

end ProbabilityPowering

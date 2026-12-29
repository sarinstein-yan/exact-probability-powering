import ProbabilityPowering.UniformSubsetScaling

set_option autoImplicit false

/-! # Joint weak convergence of the actual consecutive seen/exemption sizes -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Classical

section IID

variable {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

theorem iidStream_map_real_coordinate (p : PMF β) (F : β → ℝ) (i : ℕ) :
    (iidStream p).map (fun σ => F (σ i)) = p.toMeasure.map F := by
  calc
    _ = ((iidStream p).map (fun σ => σ i)).map F :=
      (Measure.map_map (measurable_of_countable F) (measurable_pi_apply i)).symm
    _ = _ := by rw [iidStream, Measure.infinitePi_map_eval]

theorem iidStream_real_pair_law (p : PMF β) (F G : β → ℝ) :
    (iidStream p).map (fun σ => (F (σ 0), G (σ 1))) =
      (p.toMeasure.map F).prod (p.toMeasure.map G) := by
  have hf : Measurable (fun σ : ℕ → β => F (σ 0)) :=
    (measurable_of_countable F).comp (measurable_pi_apply 0)
  have hg : Measurable (fun σ : ℕ → β => G (σ 1)) :=
    (measurable_of_countable G).comp (measurable_pi_apply 1)
  have hi : IndepFun (fun σ : ℕ → β => F (σ 0)) (fun σ => G (σ 1)) (iidStream p) :=
    ((iidStream_independent p).indepFun (by decide : (0 : ℕ) ≠ 1)).comp
      (measurable_of_countable F) (measurable_of_countable G)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hi,
    iidStream_map_real_coordinate, iidStream_map_real_coordinate]

end IID

def uniformBlockSizePair (n : ℕ) (σ : ℕ → CollisionBlock (Fin (n + 1)) 2) : ℝ × ℝ :=
  ((↑(σ 0).word.toFinset.card : ℝ) / Real.sqrt ((n : ℝ) + 1),
    (↑(σ 1).toCollisionMap.exempt.card : ℝ) / Real.sqrt ((n : ℝ) + 1))

theorem measurable_uniformBlockSizePair (n : ℕ) : Measurable (uniformBlockSizePair n) :=
  ((measurable_of_countable (fun B : CollisionBlock (Fin (n + 1)) 2 =>
    (B.word.toFinset.card : ℝ) / Real.sqrt ((n : ℝ) + 1))).comp (measurable_pi_apply 0)).prodMk
  ((measurable_of_countable (fun B : CollisionBlock (Fin (n + 1)) 2 =>
    (B.toCollisionMap.exempt.card : ℝ) / Real.sqrt ((n : ℝ) + 1))).comp (measurable_pi_apply 1))

def uniformOracleSizePair (n : ℕ) (ω : ℕ → Fin (n + 1)) : ℝ × ℝ :=
  uniformBlockSizePair n (decodedBlocks 2 (by decide) ω)

theorem uniformOracleSizePair_eq_sets (n : ℕ) (ω : ℕ → Fin (n + 1)) :
    uniformOracleSizePair n ω =
      ((↑(oracleSeenExemptPair 2 (by decide) ω).1.card : ℝ) / Real.sqrt ((n : ℝ) + 1),
        (↑(oracleSeenExemptPair 2 (by decide) ω).2.card : ℝ) / Real.sqrt ((n : ℝ) + 1)) := rfl

theorem measurable_uniformOracleSizePair (n : ℕ) : Measurable (uniformOracleSizePair n) :=
  (measurable_uniformBlockSizePair n).comp (measurable_decodedBlocks (by decide))

/-- This law is defined directly from the single original label oracle. -/
def uniformSizePairLaw (n : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(iidStream (uniformSource n)).map (uniformOracleSizePair n),
    Measure.isProbabilityMeasure_map (measurable_uniformOracleSizePair n).aemeasurable⟩

def rayleighPairLaw : ProbabilityMeasure (ℝ × ℝ) := rayleighLaw.prod rayleighLaw

theorem uniformSizePairLaw_eq_prod (n : ℕ) :
    uniformSizePairLaw n = (uniformSeenSizeLaw n).prod (uniformExemptSizeLaw n) := by
  apply Subtype.ext
  change (iidStream (uniformSource n)).map (uniformOracleSizePair n) =
    ((uniformSeenSizeLaw n : ProbabilityMeasure ℝ) : Measure ℝ).prod (uniformExemptSizeLaw n : Measure ℝ)
  calc
    _ = ((iidStream (uniformSource n)).map (decodedBlocks 2 (by decide))).map
        (uniformBlockSizePair n) := by
      rw [Measure.map_map (measurable_uniformBlockSizePair n) (measurable_decodedBlocks (by decide))]
      rfl
    _ = _ := by
      rw [decodedBlocks_law]
      exact iidStream_real_pair_law (collisionBlockLaw (uniformSource n) 2 (by decide))
        (fun B => (B.word.toFinset.card : ℝ) / Real.sqrt ((n : ℝ) + 1))
        (fun B => (B.toCollisionMap.exempt.card : ℝ) / Real.sqrt ((n : ℝ) + 1))

theorem tendsto_uniformSizePairLaw : Tendsto uniformSizePairLaw atTop (𝓝 rayleighPairLaw) := by
  rw [show uniformSizePairLaw = fun n => (uniformSeenSizeLaw n).prod (uniformExemptSizeLaw n) from
    funext uniformSizePairLaw_eq_prod]
  exact (ProbabilityMeasure.continuous_prod.tendsto (rayleighLaw, rayleighLaw)).comp
    (tendsto_uniformSeenSizeLaw.prodMk_nhds tendsto_uniformExemptSizeLaw)

end ProbabilityPowering
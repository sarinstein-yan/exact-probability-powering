import ProbabilityPowering.UniformFiniteExpectation
import ProbabilityPowering.RemainingEmbedding
import ProbabilityPowering.SingletonCFTP

set_option autoImplicit false

/-! # Finite positive uniform support in an arbitrary countable ambient alphabet

An embedding adds arbitrarily many zero-mass labels. The block distribution,
finite kernel, remaining means, and actual algorithm costs are transferred.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem remainingMapMean_eq_integral {γ : Type*} [DecidableEq γ] [Countable γ]
    (p : PMF γ) {k : ℕ} (hk : 0 < k) (S : Finset γ) :
    (remainingMapMean p hk S).toReal =
      ∫ σ, (ENat.toENNReal (remainingMapTime S σ)).toReal ∂iidStream (collisionBlockLaw p k hk) := by
  symm
  apply integral_toReal
  · exact (measurable_stoppingTimeENNReal (remainingMapTime_isStoppingTime S)).aemeasurable
  · exact ae_lt_top (measurable_stoppingTimeENNReal (remainingMapTime_isStoppingTime S))
      (remainingMapMean_ne_top p hk S)

variable {α β : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
  [DecidableEq β] [Countable β] {k : ℕ}

theorem uniformRemainingMaps_eq_integral (hk : 0 < k) (m : ℕ) :
    uniformRemainingMaps α k hk m =
      ∫ σ, (ENat.toENNReal (remainingMapTime (cardinalityRepresentative α m) σ)).toReal
        ∂iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk) := by
  rw [uniformRemainingMaps, uniformRemainingMean, remainingMapMean_eq_integral]

omit [DecidableEq α] [Countable β] in
theorem uniform_embedded_source_apply (e : α ↪ β) (b : β) :
    (PMF.uniformOfFintype α).map e b =
      if b ∈ Set.range e then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    rw [if_pos (Set.mem_range_self a), pmf_map_embedding_apply, PMF.uniformOfFintype_apply]
  · rw [if_neg hb, PMF.map_apply]
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    exact if_neg (fun h => hb ⟨a, h.symm⟩)

omit [DecidableEq α] [DecidableEq β] [Countable β] in
theorem uniform_embedded_source_support (e : α ↪ β) :
    ((PMF.uniformOfFintype α).map e).support = Set.range e := by
  rw [PMF.support_map]
  simp

omit [DecidableEq α] [Countable β] in
theorem uniform_source_eq_embedded (p : PMF β) (e : α ↪ β)
    (hp : ∀ b, p b = if b ∈ Set.range e then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) :
    p = (PMF.uniformOfFintype α).map e := by
  apply PMF.ext
  intro b
  rw [hp, uniform_embedded_source_apply]

theorem uniform_embedded_distinct_law (hk : 0 < k) (e : α ↪ β) :
    (collisionBlockLaw ((PMF.uniformOfFintype α).map e) k hk).map
      (fun B => B.word.toFinset.card) = uniformBlockDistinctLaw α k hk := by
  rw [← collisionBlockLaw_embed, PMF.map_comp]
  unfold uniformBlockDistinctLaw
  congr 1
  funext B
  simp only [Function.comp_apply, CollisionBlock.seen_embed,
    Finset.card_image_of_injective _ e.injective]

theorem uniform_embedded_kernel (hk : 0 < k) (e : α ↪ β) (S : Finset α) (ℓ : ℕ) :
    (collisionBlockLaw ((PMF.uniformOfFintype α).map e) k hk).map
      (fun B => ((S.image e).image B.toCollisionMap.eval).card) ℓ =
        uniformCardinalityKernel α k hk S.card ℓ := by
  rw [← collisionBlockLaw_embed, PMF.map_comp]
  have hf : (fun B : CollisionBlock α k =>
      ((S.image e).image (B.embed e).toCollisionMap.eval).card) =
      fun B => (S.image B.toCollisionMap.eval).card := by
    funext B
    rw [CollisionBlock.image_embed, Finset.card_image_of_injective _ e.injective]
  change ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
    (fun B => ((S.image e).image (B.embed e).toCollisionMap.eval).card)) ℓ = _
  rw [hf, uniformCardinalityKernel_actual_law]

theorem uniform_embedded_remainingMean (hk : 0 < k) (e : α ↪ β) (S : Finset α) :
    remainingMapMean ((PMF.uniformOfFintype α).map e) hk (S.image e) =
      uniformRemainingMean α k hk S.card := by
  rw [remainingMapMean_embed, uniform_remainingMapMean_card]

theorem uniform_embedded_meanMapCount (hk : 0 < k) (e : α ↪ β) (hn : 2 ≤ Fintype.card α) :
    meanMapCount ((PMF.uniformOfFintype α).map e) k hk =
      uniformRemainingMean α k hk (Fintype.card α) := by
  rw [meanMapCount_embed, uniform_meanMapCount_eq_remaining hk hn]

theorem uniform_embedded_forced_first (hk : 0 < k) (e : α ↪ β) :
    meanMapCount ((PMF.uniformOfFintype α).map e) k hk = 1 +
      ∑ d ∈ Finset.Icc 1 (Fintype.card α),
        uniformBlockDistinctLaw α k hk d * uniformRemainingMean α k hk d := by
  rw [meanMapCount_embed, uniform_meanMapCount_forced_first]

variable [MeasurableSpace β] [MeasurableSingletonClass β]

theorem uniform_embedded_oracle_cost (hk : 0 < k) (e : α ↪ β) (hn : 2 ≤ Fintype.card α) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream ((PMF.uniformOfFintype α).map e)) =
      meanBlockLength (PMF.uniformOfFintype α) k hk * uniformRemainingMean α k hk (Fintype.card α) := by
  rw [oracleCost_wald _ hk, meanBlockLength_embed, uniform_embedded_meanMapCount hk e hn]

omit [DecidableEq α] in
theorem iidStream_ae_uniform_embedded_singleton (hk : 0 < k) (e : α ↪ β)
    (hn : Fintype.card α = 1) :
    ∀ᵐ ω ∂iidStream ((PMF.uniformOfFintype α).map e),
      cftpTime (decodedBlocks k hk ω) = 1 ∧ oracleCallTime k ω = (k : ℕ) := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hn
  apply iidStream_ae_singleton_oracle _ hk (e a)
  rw [uniform_embedded_source_support]
  rintro b ⟨c, rfl⟩
  change e c = e a
  exact congrArg e (ha c)

end ProbabilityPowering

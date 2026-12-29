import ProbabilityPowering.SubsetIntersectionMixture
import ProbabilityPowering.BlockCost

set_option autoImplicit false

/-! # Exact seen/exemption pair laws on the original IID oracle -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

variable {α β : Type*} [DecidableEq α] [Fintype α]

local instance uniformSubsetOracleMeasurable : MeasurableSpace (Finset α) := ⊤

section IID

variable [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [DecidableEq α] in
theorem iidStream_subset_coordinate_mass (p : PMF β) (F : β → Finset α) (i : ℕ)
    (s : Finset α) : iidStream p {ω | F (ω i) = s} = p.map F s := by
  have hf : Measurable F := measurable_of_countable F
  change iidStream p ((fun ω : ℕ → β => ω i) ⁻¹' (F ⁻¹' {s})) = _
  rw [← Measure.map_apply (measurable_pi_apply i) (hf (measurableSet_singleton s)),
    iidStream, Measure.infinitePi_map_eval,
    ← PMF.toMeasure_map_apply F p {s} hf (measurableSet_singleton s),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]

theorem iidStream_subsetPairLaw (p : PMF β) (F G : β → Finset α) :
    (iidStream p).map (fun ω => (F (ω 0), G (ω 1))) =
      (independentSubsetPairLaw (p.map F) (p.map G)).toMeasure := by
  have hf : Measurable F := measurable_of_countable F
  have hg : Measurable G := measurable_of_countable G
  have hm : Measurable (fun ω : ℕ → β => (F (ω 0), G (ω 1))) :=
    (hf.comp (measurable_pi_apply 0)).prodMk (hg.comp (measurable_pi_apply 1))
  have hi := ((iidStream_independent p).indepFun (by decide : (0 : ℕ) ≠ 1)).comp hf hg
  apply Measure.ext_of_singleton
  rintro ⟨s, t⟩
  rw [Measure.map_apply hm (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), independentSubsetPairLaw_apply]
  have he : (fun ω : ℕ → β => (F (ω 0), G (ω 1))) ⁻¹' {(s, t)} =
      (fun ω => F (ω 0)) ⁻¹' {s} ∩ (fun ω => G (ω 1)) ⁻¹' {t} := by
    ext ω
    simp
  have hprob := hi.measure_inter_preimage_eq_mul {s} {t}
    (measurableSet_singleton s) (measurableSet_singleton t)
  dsimp only [Function.comp_def] at hprob
  rw [he, hprob]
  change iidStream p {ω | F (ω 0) = s} * iidStream p {ω | G (ω 1) = t} = _
  rw [iidStream_subset_coordinate_mass, iidStream_subset_coordinate_mass]

end IID

variable [Nonempty α] {k : ℕ}

def blockSeenExemptPair (σ : ℕ → CollisionBlock α k) : Finset α × Finset α :=
  ((σ 0).word.toFinset, (σ 1).toCollisionMap.exempt)

omit [Nonempty α] in
theorem measurable_blockSeenExemptPair : Measurable (blockSeenExemptPair (α := α) (k := k)) :=
  ((measurable_of_countable (fun B : CollisionBlock α k => B.word.toFinset)).comp
    (measurable_pi_apply 0)).prodMk
  ((measurable_of_countable (fun B : CollisionBlock α k => B.toCollisionMap.exempt)).comp
    (measurable_pi_apply 1))

theorem uniform_blockSeenExemptPair_law (hk : 0 < k) :
    (iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)).map blockSeenExemptPair =
      (independentSubsetPairLaw (uniformBlockSeenLaw α k hk)
        (uniformBlockExemptLaw α k hk)).toMeasure := by
  exact iidStream_subsetPairLaw (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
    (fun B => B.word.toFinset) (fun B => B.toCollisionMap.exempt)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

def oracleSeenExemptPair (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : Finset α × Finset α :=
  blockSeenExemptPair (decodedBlocks k hk ω)

omit [Nonempty α] in
theorem measurable_oracleSeenExemptPair (hk : 0 < k) :
    Measurable (oracleSeenExemptPair (α := α) k hk) :=
  measurable_blockSeenExemptPair.comp (measurable_decodedBlocks hk)

theorem uniform_oracleSeenExemptPair_law (hk : 0 < k) :
    (iidStream (PMF.uniformOfFintype α)).map (oracleSeenExemptPair k hk) =
      (independentSubsetPairLaw (uniformBlockSeenLaw α k hk)
        (uniformBlockExemptLaw α k hk)).toMeasure := by
  calc
    _ = ((iidStream (PMF.uniformOfFintype α)).map (decodedBlocks k hk)).map
        blockSeenExemptPair := by
      rw [Measure.map_map measurable_blockSeenExemptPair (measurable_decodedBlocks hk)]
      rfl
    _ = _ := by rw [decodedBlocks_law, uniform_blockSeenExemptPair_law]

/-- The manuscript's hypergeometric factor, for consecutive blocks decoded from one oracle. -/
theorem uniform_oracleSeenExemptPair_disjoint_sizes (hk : 0 < k) (a b : ℕ) :
    iidStream (PMF.uniformOfFintype α)
      {ω | (oracleSeenExemptPair k hk ω).1.card = a ∧
        (oracleSeenExemptPair k hk ω).2.card = b ∧
        Disjoint (oracleSeenExemptPair k hk ω).1 (oracleSeenExemptPair k hk ω).2} =
      (uniformBlockSeenLaw α k hk).map Finset.card a *
        (uniformBlockExemptLaw α k hk).map Finset.card b *
        hypergeometricAvoidance (Fintype.card α) a b := by
  let E : Set (Finset α × Finset α) :=
    {st | st.1.card = a ∧ st.2.card = b ∧ Disjoint st.1 st.2}
  have hm : MeasurableSet E := (Set.to_countable E).measurableSet
  change iidStream (PMF.uniformOfFintype α) (oracleSeenExemptPair k hk ⁻¹' E) = _
  rw [← Measure.map_apply (measurable_oracleSeenExemptPair hk) hm,
    uniform_oracleSeenExemptPair_law, PMF.toMeasure_apply_eq_toOuterMeasure]
  exact independentSubsetPairLaw_disjoint_sizes _ _ (uniformBlockExemptLaw_exchangeable hk) a b

theorem uniform_oracleSeenExemptPair_disjoint_probability (hk : 0 < k) :
    iidStream (PMF.uniformOfFintype α)
      {ω | Disjoint (oracleSeenExemptPair k hk ω).1 (oracleSeenExemptPair k hk ω).2} =
      ∑' a : ℕ, ∑' b : ℕ,
        (uniformBlockSeenLaw α k hk).map Finset.card a *
          (uniformBlockExemptLaw α k hk).map Finset.card b *
          hypergeometricAvoidance (Fintype.card α) a b := by
  let E : Set (Finset α × Finset α) := {st | Disjoint st.1 st.2}
  have hm : MeasurableSet E := (Set.to_countable E).measurableSet
  change iidStream (PMF.uniformOfFintype α) (oracleSeenExemptPair k hk ⁻¹' E) = _
  rw [← Measure.map_apply (measurable_oracleSeenExemptPair hk) hm,
    uniform_oracleSeenExemptPair_law]
  exact independentSubsetPairLaw_disjoint_probability _ _ (uniformBlockExemptLaw_exchangeable hk)

end ProbabilityPowering

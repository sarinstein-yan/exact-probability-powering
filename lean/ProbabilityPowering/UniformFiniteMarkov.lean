import ProbabilityPowering.UniformFiniteKernel
import ProbabilityPowering.ImageIteration

set_option autoImplicit false

/-! # The cardinality kernel conditional on the complete past

The history event is arbitrary, so the transition identity proves the
Markov property with respect to all earlier blocks, not only the current
cardinality's marginal law.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

local instance uniformFiniteHistoryMeasurable : MeasurableSpace (List (CollisionBlock α k)) := ⊤
local instance uniformFiniteImageMeasurable : MeasurableSpace (Finset α) := ⊤

theorem uniform_image_step_history (hk : 0 < k) (n : ℕ)
    (F : List (CollisionBlock α k) → Finset α)
    (E : Set (List (CollisionBlock α k))) (m ℓ : ℕ) :
    iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | (samples σ n ∈ E ∧ (F (samples σ n)).card = m) ∧
        ((F (samples σ n)).image (σ n).toCollisionMap.eval).card = ℓ} =
    iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | samples σ n ∈ E ∧ (F (samples σ n)).card = m} *
        uniformCardinalityKernel α k hk m ℓ := by
  let p := collisionBlockLaw (PMF.uniformOfFintype α) k hk
  let μ := iidStream p
  let X := fun σ : ℕ → CollisionBlock α k => samples σ n
  let Q : Set (List (CollisionBlock α k)) := {w | w ∈ E ∧ (F w).card = m}
  let V : Set (List (CollisionBlock α k) × CollisionBlock α k) :=
    {z | z.1 ∈ Q ∧ ((F z.1).image z.2.toCollisionMap.eval).card = ℓ}
  have hX : Measurable X := measurable_samples_top n
  have hQ : MeasurableSet Q := MeasurableSpace.measurableSet_top
  have hV : MeasurableSet V := (Set.to_countable V).measurableSet
  have hmap : μ.map (fun σ => (X σ, σ n)) = (μ.map X).prod p.toMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      (measurable_pi_apply n).aemeasurable).mp (iidStream_coordinate_indep_samples p n).symm]
    congr 1
    exact Measure.infinitePi_map_eval _ n
  change μ ((fun σ => (X σ, σ n)) ⁻¹' V) = μ (X ⁻¹' Q) * _
  rw [← Measure.map_apply (hX.prodMk (measurable_pi_apply n)) hV,
    hmap, Measure.prod_apply hV]
  calc
    _ = ∫⁻ w, Q.indicator (fun _ => uniformCardinalityKernel α k hk m ℓ) w ∂μ.map X := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ Q
      · have he : Prod.mk w ⁻¹' V =
            {B | ((F w).image B.toCollisionMap.eval).card = ℓ} := by
          ext B
          simp only [V, Set.mem_preimage, Set.mem_setOf_eq, hw, true_and]
        rw [he, Set.indicator_of_mem hw,
          PMF.toMeasure_apply_eq_toOuterMeasure_apply _
            ((Set.to_countable _).measurableSet),
          uniformCardinalityKernel_probability hk (F w) ℓ, hw.2]
      · have he : Prod.mk w ⁻¹' V = ∅ := by
          ext B
          simp only [V, Set.mem_preimage, Set.mem_setOf_eq, hw, false_and, Set.mem_empty_iff_false]
        rw [he, measure_empty, Set.indicator_of_notMem hw]
    _ = uniformCardinalityKernel α k hk m ℓ * (μ.map X) Q :=
      lintegral_indicator_const hQ _
    _ = _ := by rw [Measure.map_apply hX hQ, mul_comm]

theorem uniform_forward_cardinality_markov (hk : 0 < k) (n : ℕ)
    (E : Set (List (CollisionBlock α k))) (m ℓ : ℕ) :
    iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | (samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m) ∧
        (forwardBlockImage σ (n + 1)).card = ℓ} =
    iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m} *
        uniformCardinalityKernel α k hk m ℓ := by
  simpa only [blockListImage_samples, forwardBlockImage_succ] using
    uniform_image_step_history hk (n + 1) blockListImage E m ℓ

theorem uniform_forward_cardinality_conditional (hk : 0 < k) (n : ℕ)
    (E : Set (List (CollisionBlock α k))) (m ℓ : ℕ)
    (hE : iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m} ≠ 0) :
    iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | (samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m) ∧
        (forwardBlockImage σ (n + 1)).card = ℓ} /
    iidStream (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
      {σ | samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m} =
        uniformCardinalityKernel α k hk m ℓ := by
  rw [uniform_forward_cardinality_markov hk n E m ℓ, mul_comm,
    ENNReal.mul_div_cancel_right hE (measure_ne_top _ _)]

omit [Nonempty α] in
theorem measurableSet_forward_history_card (n : ℕ)
    (E : Set (List (CollisionBlock α k))) (m : ℕ) :
    MeasurableSet {σ | samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m} := by
  have he : {σ | samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m} =
      (fun σ => samples σ (n + 1)) ⁻¹' {w | w ∈ E ∧ (blockListImage w).card = m} := by
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, blockListImage_samples]
  rw [he]
  exact (measurable_samples_top (n + 1)) MeasurableSpace.measurableSet_top

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Transfer of the full-history Markov identity to the original sample-only
oracle through the already proved complete decoded-block stream law. -/
theorem uniform_oracle_cardinality_markov (hk : 0 < k) (n : ℕ)
    (E : Set (List (CollisionBlock α k))) (m ℓ : ℕ) :
    iidStream (PMF.uniformOfFintype α)
      {ω | (samples (decodedBlocks k hk ω) (n + 1) ∈ E ∧
        (forwardBlockImage (decodedBlocks k hk ω) n).card = m) ∧
        (forwardBlockImage (decodedBlocks k hk ω) (n + 1)).card = ℓ} =
    iidStream (PMF.uniformOfFintype α)
      {ω | samples (decodedBlocks k hk ω) (n + 1) ∈ E ∧
        (forwardBlockImage (decodedBlocks k hk ω) n).card = m} *
        uniformCardinalityKernel α k hk m ℓ := by
  have hH := measurableSet_forward_history_card n E m
  have hL : MeasurableSet {σ : ℕ → CollisionBlock α k |
      (forwardBlockImage σ (n + 1)).card = ℓ} := by
    exact ((measurable_of_countable Finset.card).comp (measurable_forwardBlockImage (n + 1)))
      (measurableSet_singleton ℓ)
  have hHL : MeasurableSet {σ : ℕ → CollisionBlock α k |
      (samples σ (n + 1) ∈ E ∧ (forwardBlockImage σ n).card = m) ∧
        (forwardBlockImage σ (n + 1)).card = ℓ} := hH.inter hL
  have h := uniform_forward_cardinality_markov hk n E m ℓ
  rw [← decodedBlocks_law (PMF.uniformOfFintype α) hk,
    Measure.map_apply (measurable_decodedBlocks hk) hHL,
    Measure.map_apply (measurable_decodedBlocks hk) hH] at h
  exact h

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem forwardBlockImage_card_antitone (σ : ℕ → CollisionBlock α k) :
    Antitone (fun n => (forwardBlockImage σ n).card) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [forwardBlockImage_succ]
  exact (σ (n + 1)).toCollisionMap.image_card_le _

end ProbabilityPowering

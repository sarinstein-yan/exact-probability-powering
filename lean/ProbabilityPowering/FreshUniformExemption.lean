import ProbabilityPowering.UniformExemptMembership
import ProbabilityPowering.ImageIteration

set_option autoImplicit false

/-! # Fresh-map exemption probabilities for past-measurable anchors -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

theorem indepFun_relation_probability_eq {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure γ) [IsProbabilityMeasure ν]
    (X : Ω → β) (Y : Ω → γ) (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y μ) (hLaw : μ.map Y = ν) (R : β → γ → Prop) (c : ℝ≥0∞)
    (hR : ∀ x, ν {y | R x y} = c) : μ {ω | R (X ω) (Y ω)} = c := by
  let E : Set (β × γ) := {xy | R xy.1 xy.2}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  change μ ((fun ω => (X ω, Y ω)) ⁻¹' E) = c
  rw [← Measure.map_apply (hX.prodMk hY) hE,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hi,
    hLaw, Measure.prod_apply hE]
  have he (x : β) : Prod.mk x ⁻¹' E = {y | R x y} := rfl
  simp_rw [he, hR]
  simp [Measure.map_apply hX]

def finiteSetAnchor {α : Type*} [Nonempty α] (S : Finset α) : α :=
  if h : S.Nonempty then h.choose else Classical.arbitrary α

theorem finiteSetAnchor_mem {α : Type*} [Nonempty α] (S : Finset α) (hS : S.Nonempty) :
    finiteSetAnchor S ∈ S := by
  simp only [finiteSetAnchor, dif_pos hS]
  exact hS.choose_spec

local instance freshExemptionFinsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

theorem uniform_pastWinner_exempt_probability (n k : ℕ) (hk : 0 < k)
    (i j : ℕ) (hij : i ≠ j) :
    iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | (σ i).winner ∈ (σ j).toCollisionMap.exempt} =
        ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  let p := collisionBlockLaw (uniformSource n) k hk
  refine indepFun_relation_probability_eq (iidStream p) p.toMeasure
    (fun σ => (σ i).winner) (fun σ => σ j)
    ((measurable_of_countable CollisionBlock.winner).comp (measurable_pi_apply i))
    (measurable_pi_apply j) ?_ ?_ (fun a B => a ∈ B.toCollisionMap.exempt) _ ?_
  · exact ((iidStream_independent p).indepFun hij).comp
      (measurable_of_countable CollisionBlock.winner) measurable_id
  · exact Measure.infinitePi_map_eval _ j
  · intro a
    exact uniformBlock_exempt_probability_eq_ofReal n k hk a

set_option maxHeartbeats 800000 in
theorem uniform_forwardAnchor_exempt_probability (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | finiteSetAnchor (forwardBlockImage σ m) ∈ (σ (m + 1)).toCollisionMap.exempt} =
        ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  let p := collisionBlockLaw (uniformSource n) k hk
  refine indepFun_relation_probability_eq (iidStream p) p.toMeasure
    (fun σ => finiteSetAnchor (forwardBlockImage σ m)) (fun σ => σ (m + 1))
    ((measurable_of_countable finiteSetAnchor).comp (measurable_forwardBlockImage m))
    (measurable_pi_apply (m + 1)) ?_ ?_ (fun a B => a ∈ B.toCollisionMap.exempt) _ ?_
  · exact (forwardBlockImage_indep_next (uniformSource n) hk m).comp
      (measurable_of_countable finiteSetAnchor) measurable_id
  · exact Measure.infinitePi_map_eval _ (m + 1)
  · intro a
    exact uniformBlock_exempt_probability_eq_ofReal n k hk a

theorem uniform_forward_subset_exempt_probability_le (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | forwardBlockImage σ m ⊆ (σ (m + 1)).toCollisionMap.exempt} ≤
        ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  rw [← uniform_forwardAnchor_exempt_probability n k hk m]
  apply measure_mono
  intro σ hσ
  exact hσ (finiteSetAnchor_mem _ (forwardBlockImage_nonempty σ m))

end ProbabilityPowering

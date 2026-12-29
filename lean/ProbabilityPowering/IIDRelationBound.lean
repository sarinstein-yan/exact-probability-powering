import ProbabilityPowering.UniformSubsetJoint

set_option autoImplicit false

/-! # Bounds for a relation between two independent consecutive coordinates -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

variable {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

omit [Countable β] [MeasurableSingletonClass β] in
theorem iidStream_pair_law (p : PMF β) :
    (iidStream p).map (fun σ => (σ 0, σ 1)) = p.toMeasure.prod p.toMeasure := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_apply 1).aemeasurable).mp
      ((iidStream_independent p).indepFun (by decide : (0 : ℕ) ≠ 1)),
    iidStream, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- A uniform bound on each section also bounds the independent pair event. -/
theorem iidStream_relation_probability_le (p : PMF β) (R : β → β → Prop) (c : ℝ≥0∞)
    (hR : ∀ x, p.toMeasure {y | R x y} ≤ c) :
    iidStream p {σ | R (σ 0) (σ 1)} ≤ c := by
  let E : Set (β × β) := {xy | R xy.1 xy.2}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  change iidStream p ((fun σ => (σ 0, σ 1)) ⁻¹' E) ≤ c
  rw [← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hE,
    iidStream_pair_law, Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _x : β, c ∂p.toMeasure := lintegral_mono (fun x => hR x)
    _ = _ := by simp

end ProbabilityPowering

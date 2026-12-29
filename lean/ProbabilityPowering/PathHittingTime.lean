import ProbabilityPowering.ClockPathRegularity
import ProbabilityPowering.SubcollectionStopping

set_option autoImplicit false

/-! # Collision times as measurable functions of the selected label paths -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

/-- The first threshold crossing, recovered from rational observations.
The value is infinite if no rational observation crosses the threshold. -/
def countPathHittingTime {β : Type*} (k : ℕ) (X : β → ℝ≥0 → ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 ≤ q ∧ ∃ a, k ≤ X a (Real.toNNReal (q : ℝ))
    then ENNReal.ofReal (q : ℝ) else ⊤

theorem measurable_countPathHittingTime {β : Type*} [Countable β] (k : ℕ) :
    Measurable (countPathHittingTime (β := β) k) := by
  apply Measurable.iInf
  intro q
  have he : MeasurableSet {X : β → ℝ≥0 → ℕ |
      ∃ a, k ≤ X a (Real.toNNReal (q : ℝ))} := by
    have hm : MeasurableSet (⋃ a : β, {X : β → ℝ≥0 → ℕ |
        k ≤ X a (Real.toNNReal (q : ℝ))}) := MeasurableSet.iUnion (fun a : β =>
      measurableSet_le measurable_const
        ((measurable_pi_apply (Real.toNNReal (q : ℝ))).comp (measurable_pi_apply a)))
    convert hm using 1
    ext X
    simp only [mem_iUnion, mem_setOf_eq]
  apply Measurable.ite
  · by_cases hq : 0 ≤ q
    · simpa only [hq, true_and] using he
    · simp only [hq, false_and, setOf_false, MeasurableSet.empty]
  · exact measurable_const
  · exact measurable_const

variable {α : Type*} [DecidableEq α]

theorem clockedSubcollectionTime_survives_iff {z : (ℕ → α) × (ℕ → ℝ)}
    (hξ : ValidClocks z.2) (k : ℕ) (S : Set α) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < clockedSubcollectionTime k S z ↔
      ∀ a : S, clockLabelCounts t z a < k := by
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ t
  simp_rw [clockLabelCounts_of_count t z n hn]
  rw [clockedSubcollectionTime, clockedTime_survives_iff _ z.1 hξ ht hn,
    lt_iff_not_ge, subcollectionCollisionTime_le_iff]
  simp only [not_exists, not_and, not_le, Subtype.forall]

theorem clockedSubcollectionTime_eq_pathHittingTime
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) (k : ℕ) (S : Set α) :
    clockedSubcollectionTime k S z =
      countPathHittingTime k (fun a : S => fun t => clockLabelCounts t z a) := by
  let τ := clockedSubcollectionTime k S z
  have hcross (q : ℚ) (hq : 0 ≤ q) :
      τ ≤ ENNReal.ofReal (q : ℝ) ↔
        ∃ a : S, k ≤ clockLabelCounts (Real.toNNReal (q : ℝ)) z a := by
    have hqr : (0 : ℝ) ≤ q := Rat.cast_nonneg.mpr hq
    rw [Real.coe_toNNReal _ hqr]
    simpa only [τ, not_lt, not_forall] using
      not_congr (clockedSubcollectionTime_survives_iff hξ k S hqr)
  apply le_antisymm
  · apply le_iInf
    intro q
    split_ifs with hq
    · exact (hcross q hq.1).mpr hq.2
    · exact le_top
  · by_contra hn
    have hlt : τ < countPathHittingTime k (fun a : S => fun t => clockLabelCounts t z a) :=
      lt_of_not_ge hn
    obtain ⟨q, hq, htq, hqH⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    have hc := (hcross q hq).mp htq.le
    have hle : countPathHittingTime k (fun a : S => fun t => clockLabelCounts t z a) ≤
        ENNReal.ofReal (q : ℝ) :=
      (iInf_le _ q).trans_eq (if_pos ⟨hq, hc⟩)
    exact (not_lt_of_ge hle) hqH

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] [MeasurableSingletonClass α] in
theorem clockedSubcollectionTime_ae_eq_pathHittingTime (p : PMF α) (k : ℕ) (S : Set α) :
    clockedSubcollectionTime k S =ᵐ[clockedOracleLaw p]
      fun z => countPathHittingTime k (fun a : S => clockLabelProcess (a : α) z) := by
  have hc : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  filter_upwards [hc] with z hz
  exact clockedSubcollectionTime_eq_pathHittingTime hz k S

theorem clockLabelProcess_indep_outsideCollisionTime (p : PMF α) (a : α) (k : ℕ) :
    IndepFun (clockLabelProcess a)
      (clockedSubcollectionTime k (({a} : Set α)ᶜ)) (clockedOracleLaw p) := by
  have h := (clockLabelProcess_indep_outside p a).comp measurable_id
    (measurable_countPathHittingTime k)
  exact h.congr (Filter.EventuallyEq.refl _ _)
    (clockedSubcollectionTime_ae_eq_pathHittingTime p k (({a} : Set α)ᶜ)).symm

theorem clockLabelProcess_indep_outsideCollisionTime_toReal (p : PMF α) (a : α) (k : ℕ) :
    IndepFun (clockLabelProcess a)
      (fun z => (clockedSubcollectionTime k (({a} : Set α)ᶜ) z).toReal)
      (clockedOracleLaw p) :=
  (clockLabelProcess_indep_outsideCollisionTime p a k).comp measurable_id ENNReal.measurable_toReal

end ProbabilityPowering

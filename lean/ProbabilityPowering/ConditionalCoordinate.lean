import ProbabilityPowering.ConditionalPair

set_option autoImplicit false

/-! # Revealing all but one independent coordinate

The branch predicate factors into a condition on the revealed coordinates
and a condition on the unrevealed coordinate. In the no-MASK branch this
gives exactly the selected row conditioned away from MASK. The complement
branch retains the entire original draw.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {H α β : Type*}

def conditionalKernelJoint (ν : PMF H) (R : H → PMF α) : PMF (H × α) :=
  ν.bind (fun h => (R h).map (fun a => (h, a)))

theorem conditionalKernelJoint_apply (ν : PMF H) (R : H → PMF α) (h : H) (a : α) :
    conditionalKernelJoint ν R (h, a) = ν h * R h a := by
  classical
  rw [conditionalKernelJoint, PMF.bind_apply, tsum_eq_single h]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  · intro h' hh'
    simp [PMF.map_apply, Prod.mk.injEq, Ne.symm hh']

theorem conditionalKernelJoint_history (ν : PMF H) (R : H → PMF α) :
    historyMarginal (conditionalKernelJoint ν R) = ν := by
  ext h
  rw [historyMarginal_apply]
  simp only [conditionalKernelJoint_apply, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

theorem conditionalLabelLaw_eq_of_row (j : PMF (H × α)) (h : H) (c : ℝ≥0∞)
    (hc : c ≠ 0) (r : PMF α) (hr : ∀ a, j (h, a) = c * r a) :
    historyMarginal j h = c ∧ conditionalLabelLaw j h = r := by
  have hm : historyMarginal j h = c := by
    rw [historyMarginal_apply]
    simp only [hr, ENNReal.tsum_mul_left, r.tsum_coe, mul_one]
  refine ⟨hm, ?_⟩
  apply PMF.ext
  intro a
  apply (ENNReal.mul_right_inj hc (hm ▸ (historyMarginal j).apply_ne_top h)).mp
  have hf := conditionalLabelLaw_factor j h a
  rwa [hm, hr] at hf

theorem conditionalKernelJoint_conditional (ν : PMF H) (R : H → PMF α)
    (h : H) (hh : ν h ≠ 0) : conditionalLabelLaw (conditionalKernelJoint ν R) h = R h :=
  (conditionalLabelLaw_eq_of_row _ h (ν h) hh (R h)
    (conditionalKernelJoint_apply ν R h)).2

/-- The entire revealed context is kept. The predicate A is tested only for
the branch; on the true branch its exact row restriction is retained. -/
def coordinateHistory (good : H → Prop) (A : Set α) (x : H × α) : H ⊕ (H × α) :=
  if good x.1 ∧ x.2 ∈ A then Sum.inl x.1 else Sum.inr x

def coordinateHistoryJoint (ν : PMF H) (r : PMF α) (good : H → Prop) (A : Set α) :
    PMF ((H ⊕ (H × α)) × α) :=
  (conditionalKernelJoint ν (fun _ => r)).map (fun x => (coordinateHistory good A x, x.2))

theorem coordinateHistoryJoint_inl (ν : PMF H) (r : PMF α) (good : H → Prop) (A : Set α)
    (h : H) (a : α) :
    coordinateHistoryJoint ν r good A (Sum.inl h, a) =
      if good h ∧ a ∈ A then ν h * r a else 0 := by
  classical
  rw [coordinateHistoryJoint, PMF.map_apply, ENNReal.tsum_prod']
  rw [tsum_eq_single h]
  · rw [tsum_eq_single a]
    · simp [coordinateHistory, conditionalKernelJoint_apply]
    · intro b hb
      simp only [Prod.mk.injEq]
      have hne : a ≠ b := Ne.symm hb
      simp [hne]
  · intro h' hh'
    apply ENNReal.tsum_eq_zero.mpr
    intro b
    have hne : Sum.inl h ≠ coordinateHistory good A (h', b) := by
      unfold coordinateHistory
      split_ifs <;> simp [Ne.symm hh']
    simp [Prod.mk.injEq, hne]

theorem coordinateHistoryJoint_inr (ν : PMF H) (r : PMF α) (good : H → Prop) (A : Set α)
    (h : H) (a b : α) :
    coordinateHistoryJoint ν r good A (Sum.inr (h, a), b) =
      if ¬(good h ∧ a ∈ A) ∧ b = a then ν h * r a else 0 := by
  classical
  rw [coordinateHistoryJoint, PMF.map_apply, ENNReal.tsum_prod']
  rw [tsum_eq_single h]
  · rw [tsum_eq_single a]
    · by_cases he : good h ∧ a ∈ A <;> simp [coordinateHistory, he, conditionalKernelJoint_apply]
    · intro a' ha'
      have hne : Sum.inr (h, a) ≠ coordinateHistory good A (h, a') := by
        unfold coordinateHistory
        split_ifs <;> simp [Ne.symm ha']
      simp [Prod.mk.injEq, hne]
  · intro h' hh'
    apply ENNReal.tsum_eq_zero.mpr
    intro a'
    have hne : Sum.inr (h, a) ≠ coordinateHistory good A (h', a') := by
      unfold coordinateHistory
      split_ifs <;> simp [Ne.symm hh']
    simp [Prod.mk.injEq, hne]

def rowRestrictionMass (r : PMF α) (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator r a

theorem rowRestrictionMass_ne_zero (r : PMF α) (A : Set α)
    (hA : ∃ a ∈ A, a ∈ r.support) : rowRestrictionMass r A ≠ 0 := by
  obtain ⟨a, ha, hp⟩ := hA
  have hpos : 0 < A.indicator r a := by
    rw [Set.indicator_of_mem ha]
    exact (r.apply_pos_iff a).mpr hp
  exact ne_of_gt (hpos.trans_le (ENNReal.le_tsum a))

theorem restricted_row_factor (r : PMF α) (A : Set α)
    (hA : ∃ a ∈ A, a ∈ r.support) (a : α) :
    rowRestrictionMass r A * (r.filter A hA) a = A.indicator r a := by
  rw [PMF.filter_apply]
  change rowRestrictionMass r A * (A.indicator r a * (rowRestrictionMass r A)⁻¹) = _
  rw [← mul_assoc, mul_comm (rowRestrictionMass r A), mul_assoc,
    ENNReal.mul_inv_cancel (rowRestrictionMass_ne_zero r A hA)
      (r.tsum_coe_indicator_ne_top A), mul_one]

theorem coordinateHistory_conditional_true (ν : PMF H) (r : PMF α)
    (good : H → Prop) (A : Set α) (h : H) (hh : ν h ≠ 0) (hg : good h)
    (hA : ∃ a ∈ A, a ∈ r.support) :
    historyMarginal (coordinateHistoryJoint ν r good A) (Sum.inl h) =
        ν h * rowRestrictionMass r A ∧
      conditionalLabelLaw (coordinateHistoryJoint ν r good A) (Sum.inl h) = r.filter A hA := by
  apply conditionalLabelLaw_eq_of_row _ _ _
    (mul_ne_zero hh (rowRestrictionMass_ne_zero r A hA))
  intro a
  rw [coordinateHistoryJoint_inl, mul_assoc, restricted_row_factor]
  by_cases ha : a ∈ A <;> simp [hg, ha]

theorem coordinateHistory_conditional_false (ν : PMF H) (r : PMF α)
    (good : H → Prop) (A : Set α) (h : H) (a : α)
    (hh : ν h ≠ 0) (ha : r a ≠ 0) (he : ¬(good h ∧ a ∈ A)) :
    historyMarginal (coordinateHistoryJoint ν r good A) (Sum.inr (h, a)) = ν h * r a ∧
      conditionalLabelLaw (coordinateHistoryJoint ν r good A) (Sum.inr (h, a)) = PMF.pure a := by
  apply conditionalLabelLaw_eq_of_row _ _ _ (mul_ne_zero hh ha)
  intro b
  rw [coordinateHistoryJoint_inr, PMF.pure_apply]
  by_cases hb : b = a <;> simp [he, hb]

def parseConditionalJoint (j : PMF (H × α)) (parse : H → α → β) : PMF (H × β) :=
  j.map (fun x => (x.1, parse x.1 x.2))

theorem parseConditionalJoint_row (j : PMF (H × α)) (parse : H → α → β)
    (h : H) (c : ℝ≥0∞) (r : PMF α) (hr : ∀ a, j (h, a) = c * r a) (b : β) :
    parseConditionalJoint j parse (h, b) = c * (r.map (parse h)) b := by
  classical
  rw [parseConditionalJoint, PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single h]
  · rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    by_cases hb : b = parse h a <;> simp [hb, hr]
  · intro h' hh'
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    simp [Prod.mk.injEq, Ne.symm hh']

/-- Applying the full parser to the unrevealed coordinate is exact, even
when many coordinate values produce the same output label. -/
theorem conditionalLabelLaw_parse (j : PMF (H × α)) (parse : H → α → β)
    (h : H) (hh : historyMarginal j h ≠ 0) :
    conditionalLabelLaw (parseConditionalJoint j parse) h =
      (conditionalLabelLaw j h).map (parse h) := by
  apply (conditionalLabelLaw_eq_of_row _ h (historyMarginal j h) hh
    ((conditionalLabelLaw j h).map (parse h)) ?_).2
  intro b
  exact parseConditionalJoint_row j parse h _ _
    (fun a => (conditionalLabelLaw_factor j h a).symm) b

def contextualConditionalJoint {C : Type*} (ρ : PMF C) (j : C → PMF (H × α)) :
    PMF ((C × H) × α) :=
  ρ.bind (fun c => (j c).map (fun x => ((c, x.1), x.2)))

theorem contextualConditionalJoint_apply {C : Type*} (ρ : PMF C) (j : C → PMF (H × α))
    (c : C) (h : H) (a : α) :
    contextualConditionalJoint ρ j ((c, h), a) = ρ c * j c (h, a) := by
  classical
  rw [contextualConditionalJoint, PMF.bind_apply, tsum_eq_single c]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (h, a)]
    · simp
    · intro x hx
      have hne : ((c, h), a) ≠ ((c, x.1), x.2) := by
        intro he
        apply hx
        exact Prod.ext (congrArg (fun y => y.1.2) he).symm (congrArg Prod.snd he).symm
      simp [hne]
  · intro c' hc'
    simp only [PMF.map_apply]
    have hz : ∀ x : H × α, ((c, h), a) ≠ ((c', x.1), x.2) := by
      intro x he
      exact hc' (congrArg (fun y => y.1.1) he).symm
    simp [hz]

/-- Recording the predraw context preserves its natural probability and
does not change the conditional law inside that context. -/
theorem conditionalLabelLaw_context {C : Type*} (ρ : PMF C) (j : C → PMF (H × α))
    (c : C) (h : H) (hc : ρ c ≠ 0) (hh : historyMarginal (j c) h ≠ 0) :
    historyMarginal (contextualConditionalJoint ρ j) (c, h) =
        ρ c * historyMarginal (j c) h ∧
      conditionalLabelLaw (contextualConditionalJoint ρ j) (c, h) =
        conditionalLabelLaw (j c) h := by
  apply conditionalLabelLaw_eq_of_row _ _ _ (mul_ne_zero hc hh)
  intro a
  rw [contextualConditionalJoint_apply, mul_assoc, conditionalLabelLaw_factor]

end ProbabilityPowering

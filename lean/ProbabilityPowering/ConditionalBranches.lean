import ProbabilityPowering.ConditionalCoordinate

set_option autoImplicit false

/-! # Continuing only the revealed complement branch

The first branch keeps its original output. The second branch retains the
complete first-stage history and samples a fresh conditional continuation.
No branch is resampled or renormalized.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {H C D α : Type*}

def continueHistoryBranch (j : PMF ((H ⊕ C) × α)) (next : C → PMF (D × α)) :
    PMF ((H ⊕ (C × D)) × α) :=
  j.bind (fun x => match x.1 with
    | Sum.inl h => PMF.pure (Sum.inl h, x.2)
    | Sum.inr c => (next c).map (fun y => (Sum.inr (c, y.1), y.2)))

theorem continueHistoryBranch_inl (j : PMF ((H ⊕ C) × α)) (next : C → PMF (D × α))
    (h : H) (a : α) :
    continueHistoryBranch j next (Sum.inl h, a) = j (Sum.inl h, a) := by
  classical
  rw [continueHistoryBranch, PMF.bind_apply, ENNReal.tsum_prod',
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hz : ∀ c : C,
      ((next c).map (fun y => (Sum.inr (c, y.1), y.2))) (Sum.inl h, a) = 0 := by
    intro c
    simp [PMF.map_apply]
  simp only [hz, mul_zero, tsum_zero, add_zero]
  rw [tsum_eq_single h]
  · rw [tsum_eq_single a]
    · simp [PMF.pure_apply]
    · intro b hb
      simp [PMF.pure_apply, Ne.symm hb]
  · intro h' hh'
    simp [PMF.pure_apply, Ne.symm hh']

theorem continueHistoryBranch_inr (j : PMF ((H ⊕ C) × α)) (next : C → PMF (D × α))
    (c : C) (d : D) (a : α) :
    continueHistoryBranch j next (Sum.inr (c, d), a) =
      historyMarginal j (Sum.inr c) * next c (d, a) := by
  classical
  rw [continueHistoryBranch, PMF.bind_apply, ENNReal.tsum_prod',
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hm (c' : C) :
      ((next c').map (fun y => ((Sum.inr (c', y.1) : H ⊕ (C × D)), y.2)))
        (Sum.inr (c, d), a) =
        if c = c' then next c' (d, a) else 0 := by
    rw [PMF.map_apply]
    by_cases hc : c = c'
    · subst c'
      rw [if_pos rfl, tsum_eq_single (d, a)]
      · simp
      · intro y hy
        have hn : ¬(d = y.1 ∧ a = y.2) := by
          rintro ⟨hd, ha⟩
          exact hy (Prod.ext hd.symm ha.symm)
        simp only [Prod.mk.injEq, Sum.inr.injEq, true_and, if_neg hn]
    · simp [Prod.mk.injEq, hc]
  simp only [PMF.pure_apply, Prod.mk.injEq, Sum.inr_ne_inl, false_and,
    if_false, mul_zero, tsum_zero, zero_add, hm]
  rw [tsum_eq_single c]
  · simp only [if_true, ENNReal.tsum_mul_right, historyMarginal_apply]
  · intro c' hc'
    simp [Ne.symm hc']

theorem continueHistoryBranch_conditional_inl
    (j : PMF ((H ⊕ C) × α)) (next : C → PMF (D × α))
    (h : H) (hh : historyMarginal j (Sum.inl h) ≠ 0) :
    historyMarginal (continueHistoryBranch j next) (Sum.inl h) =
        historyMarginal j (Sum.inl h) ∧
      conditionalLabelLaw (continueHistoryBranch j next) (Sum.inl h) =
        conditionalLabelLaw j (Sum.inl h) := by
  apply conditionalLabelLaw_eq_of_row _ _ _ hh
  intro a
  rw [continueHistoryBranch_inl, conditionalLabelLaw_factor]

theorem continueHistoryBranch_conditional_inr
    (j : PMF ((H ⊕ C) × α)) (next : C → PMF (D × α))
    (c : C) (d : D) (hc : historyMarginal j (Sum.inr c) ≠ 0)
    (hd : historyMarginal (next c) d ≠ 0) :
    historyMarginal (continueHistoryBranch j next) (Sum.inr (c, d)) =
        historyMarginal j (Sum.inr c) * historyMarginal (next c) d ∧
      conditionalLabelLaw (continueHistoryBranch j next) (Sum.inr (c, d)) =
        conditionalLabelLaw (next c) d := by
  apply conditionalLabelLaw_eq_of_row _ _ _ (mul_ne_zero hc hd)
  intro a
  rw [continueHistoryBranch_inr, mul_assoc, conditionalLabelLaw_factor]

theorem exists_joint_row_ne_zero (j : PMF (H × α)) (h : H)
    (hh : historyMarginal j h ≠ 0) : ∃ a, j (h, a) ≠ 0 := by
  by_contra! hz
  apply hh
  rw [historyMarginal_apply]
  exact ENNReal.tsum_eq_zero.mpr hz

end ProbabilityPowering

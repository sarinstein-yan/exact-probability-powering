import ProbabilityPowering.BinaryCollisionFinite
import ProbabilityPowering.CountVector

set_option autoImplicit false

/-! # Finite collision horizon and exact finite tail sum

This is the stopping-time foundation for the finite coefficient formula.
Every length n*(k-1)+1 word on n labels has a k-fold occurrence.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem list_length_le_of_counts_lt (w : List α) (k : ℕ) (hw : ∀ a, w.count a < k) :
    w.length ≤ Fintype.card α * (k - 1) := by
  rw [← sum_wordCounts w]
  calc
    _ ≤ ∑ _a : α, (k - 1) := by
      apply Finset.sum_le_sum
      intro a _
      have ha := hw a
      change w.count a ≤ k - 1
      omega
    _ = _ := by simp

theorem collisionTime_finite_alphabet_le (k : ℕ) (ω : ℕ → α) :
    collisionTime k ω ≤ (Fintype.card α * (k - 1) + 1 : ℕ) := by
  apply (collisionTime_le_iff ω k _).mpr
  by_contra h
  push_neg at h
  have hl := list_length_le_of_counts_lt (samples ω (Fintype.card α * (k - 1) + 1)) k h
  rw [samples_length] at hl
  omega

theorem CollisionBlock.word_length_finite_bound {k : ℕ} (B : CollisionBlock α k) :
    B.word.length ≤ Fintype.card α * (k - 1) + 1 := by
  rw [B.word_length]
  exact Nat.add_le_add_right (list_length_le_of_counts_lt B.history k B.below) 1

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
theorem finite_collisionTime_tail_zero (p : PMF α) (k j : ℕ)
    (hj : Fintype.card α * (k - 1) + 1 ≤ j) :
    iidStream p {ω | (j : WithTop ℕ) < collisionTime k ω} = 0 := by
  have he : {ω : ℕ → α | (j : WithTop ℕ) < collisionTime k ω} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact (not_lt_of_ge ((collisionTime_finite_alphabet_le k ω).trans
      (WithTop.coe_le_coe.mpr hj))) hω
  rw [he, measure_empty]

theorem finite_meanCollisionTime_eq_sum (p : PMF α) (k : ℕ) :
    meanCollisionTime p k = ∑ j ∈ Finset.range (Fintype.card α * (k - 1) + 1),
      (iidStream p {ω | (j : WithTop ℕ) < collisionTime k ω}).toReal := by
  rw [meanCollisionTime, collisionTime_mean_eq_tsum_tail,
    tsum_eq_sum (s := Finset.range (Fintype.card α * (k - 1) + 1))]
  · exact ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)
  · intro j hj
    exact finite_collisionTime_tail_zero p k j
      (by simpa only [Finset.mem_range, not_lt] using hj)

end ProbabilityPowering

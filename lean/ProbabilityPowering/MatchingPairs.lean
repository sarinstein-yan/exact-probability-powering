import ProbabilityPowering.FiniteCollisionTail

set_option autoImplicit false

/-! # Matching pairs dominate the number of repeated observations -/

noncomputable section
namespace ProbabilityPowering
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Counts unordered pairs of distinct positions carrying the same label. -/
def wordMatchingPairs : List α → ℕ
  | [] => 0
  | a :: w => w.count a + wordMatchingPairs w

@[simp] theorem wordMatchingPairs_nil : wordMatchingPairs ([] : List α) = 0 := rfl

theorem wordMatchingPairs_append_singleton (w : List α) (a : α) :
    wordMatchingPairs (w ++ [a]) = wordMatchingPairs w + w.count a := by
  induction w with
  | nil => simp [wordMatchingPairs]
  | cons b w ih =>
    simp only [List.cons_append, wordMatchingPairs, List.count_append, ih,
      List.count_cons, beq_iff_eq]
    by_cases h : a = b
    · subst b; simp; omega
    · simp [h, Ne.symm h]; omega

theorem length_sub_distinct_le_matchingPairs (w : List α) :
    w.length - w.toFinset.card ≤ wordMatchingPairs w := by
  induction w with
  | nil => simp [wordMatchingPairs]
  | cons a w ih =>
    simp only [List.length_cons, List.toFinset_cons, wordMatchingPairs]
    by_cases ha : a ∈ w
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
      have hc : 0 < w.count a := List.count_pos_iff.mpr ha
      omega
    · rw [Finset.card_insert_of_notMem (by simpa using ha)]
      have hc : w.count a = 0 := List.count_eq_zero.mpr ha
      rw [hc, zero_add]
      omega

theorem wordMatchingPairs_samples (ω : ℕ → α) (m : ℕ) :
    wordMatchingPairs (samples ω m) =
      ∑ t ∈ Finset.range m, (samples ω t).count (ω t) := by
  induction m with
  | zero => simp
  | succ m ih => rw [samples_succ, wordMatchingPairs_append_singleton, ih, Finset.sum_range_succ]

theorem wordMatchingPairs_le_choose (w : List α) :
    wordMatchingPairs w ≤ w.length.choose 2 := by
  induction w with
  | nil => simp [wordMatchingPairs]
  | cons a w ih =>
    simp only [wordMatchingPairs, List.length_cons]
    have hc := List.count_le_length (a := a) (l := w)
    have hchoose : (w.length + 1).choose 2 = w.length + w.length.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hchoose]
    omega

end ProbabilityPowering

import ProbabilityPowering.CollisionKernel

set_option autoImplicit false

/-! # Finite independent lists of samples from a countable law -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal Classical

variable {α : Type*}

def iidList (p : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => p.bind (fun x => (iidList p n).map (List.cons x))

@[simp] theorem iidList_zero_apply (p : PMF α) (xs : List α) :
    iidList p 0 xs = if xs = [] then 1 else 0 := by
  simp [iidList, PMF.pure_apply]

@[simp] theorem iidList_succ_nil (p : PMF α) (n : ℕ) :
    iidList p (n + 1) [] = 0 := by
  simp [iidList, PMF.bind_apply, PMF.map_apply]

theorem iidList_succ_cons (p : PMF α) (n : ℕ) (x : α) (xs : List α) :
    iidList p (n + 1) (x :: xs) = p x * iidList p n xs := by
  rw [iidList, PMF.bind_apply]
  calc
    (∑' a, p a * (iidList p n).map (List.cons a) (x :: xs)) =
        ∑' a, if a = x then p a * iidList p n xs else 0 := by
      apply tsum_congr
      intro a
      by_cases ha : a = x
      · subst a
        simp only [PMF.map_apply, List.cons.injEq, true_and]
        congr 1
        simpa only [eq_comm] using (tsum_ite_eq xs (fun a => iidList p n a))
      · simp [PMF.map_apply, ha, Ne.symm ha]
    _ = p x * iidList p n xs := tsum_ite_eq x _

theorem iidList_apply (p : PMF α) (n : ℕ) (xs : List α) :
    iidList p n xs = if xs.length = n then wordWeight p xs else 0 := by
  induction n generalizing xs with
  | zero => cases xs <;> simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [iidList_succ_cons, ih]
      simp [mul_ite]

theorem iidList_support_length (p : PMF α) (n : ℕ) (xs : List α)
    (h : xs ∈ (iidList p n).support) : xs.length = n := by
  by_contra hn
  have hz : iidList p n xs = 0 := by rw [iidList_apply, if_neg hn]
  exact h hz

theorem wordWeight_reverse (p : α → ℝ≥0∞) (xs : List α) :
    wordWeight p xs.reverse = wordWeight p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, wordWeight_append, ih, mul_comm]

/-- Reversal invariance is a law for each fixed number of observations. It does
not assert pathwise equality of a forward and a backward random process. -/
theorem iidList_reverse (p : PMF α) (n : ℕ) :
    (iidList p n).map List.reverse = iidList p n := by
  classical
  apply PMF.ext
  intro xs
  rw [PMF.map_apply]
  trans iidList p n xs.reverse
  · rw [tsum_eq_single xs.reverse]
    · simp
    · intro ys hys
      have hne : xs ≠ ys.reverse := by
        intro heq
        have hr := congrArg List.reverse heq
        exact hys (by simpa using hr.symm)
      simp [hne]
  · simp [iidList_apply, wordWeight_reverse]

end ProbabilityPowering

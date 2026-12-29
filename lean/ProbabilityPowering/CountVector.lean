import ProbabilityPowering.ClockLabels

set_option autoImplicit false

/-! # The count-vector law of a finite IID word -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

def incrementCount (a : α) (g : α → ℕ) : α → ℕ :=
  fun b => g b + if b = a then 1 else 0

def decrementCount (a : α) (g : α → ℕ) : α → ℕ :=
  Function.update g a (g a - 1)

theorem wordCounts_cons (a : α) (w : List α) :
    wordCounts (a :: w) = incrementCount a (wordCounts w) := by
  funext b
  simp only [wordCounts, incrementCount, List.count_cons, beq_iff_eq]
  by_cases h : a = b
  · subst b
    rfl
  · simp only [if_neg h, if_neg (Ne.symm h)]

theorem decrement_incrementCount (a : α) (g : α → ℕ) :
    decrementCount a (incrementCount a g) = g := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [decrementCount, incrementCount]
  · simp [decrementCount, incrementCount, hb]

theorem increment_decrementCount (a : α) (g : α → ℕ) (ha : 0 < g a) :
    incrementCount a (decrementCount a g) = g := by
  funext b
  by_cases hb : b = a
  · subst b
    simp only [incrementCount, decrementCount, Function.update_self, if_true]
    omega
  · simp [incrementCount, decrementCount, hb]

theorem eq_incrementCount_iff (a : α) (g h : α → ℕ) :
    g = incrementCount a h ↔ 0 < g a ∧ h = decrementCount a g := by
  constructor
  · intro he
    subst g
    exact ⟨by simp [incrementCount], (decrement_incrementCount a h).symm⟩
  · rintro ⟨ha, rfl⟩
    exact (increment_decrementCount a g ha).symm

theorem pmf_map_incrementCount (r : PMF (α → ℕ)) (a : α) (g : α → ℕ) :
    r.map (incrementCount a) g = if 0 < g a then r (decrementCount a g) else 0 := by
  rw [PMF.map_apply]
  simp only [eq_incrementCount_iff]
  by_cases ha : 0 < g a
  · simp only [ha, true_and, if_true]
    exact tsum_ite_eq (decrementCount a g) r
  · simp [ha]

def iidCountLaw (p : PMF α) (n : ℕ) : PMF (α → ℕ) :=
  (iidList p n).map wordCounts

theorem iidCountLaw_zero (p : PMF α) : iidCountLaw p 0 = PMF.pure (fun _ => 0) := by
  simp only [iidCountLaw, iidList, PMF.pure_map]
  rfl

theorem iidCountLaw_succ (p : PMF α) (n : ℕ) :
    iidCountLaw p (n + 1) = p.bind (fun a => (iidCountLaw p n).map (incrementCount a)) := by
  rw [iidCountLaw, iidList, PMF.map_bind]
  congr 1
  funext a
  rw [iidCountLaw, PMF.map_comp, PMF.map_comp]
  congr 1
  funext w
  exact wordCounts_cons a w

theorem iidCountLaw_succ_apply (p : PMF α) (n : ℕ) (g : α → ℕ) :
    iidCountLaw p (n + 1) g =
      ∑' a, p a * (if 0 < g a then iidCountLaw p n (decrementCount a g) else 0) := by
  rw [iidCountLaw_succ, PMF.bind_apply]
  simp only [pmf_map_incrementCount]

theorem markedCountLaw_eq_bind (p : PMF α) (t : ℝ≥0) :
    markedCountLaw p t = (ProbabilityTheory.poissonPMF t).bind (iidCountLaw p) := by
  rw [markedCountLaw, poissonWordLaw, PMF.map_bind]
  rfl

variable [Fintype α]

theorem sum_incrementCount (a : α) (g : α → ℕ) :
    (∑ b, incrementCount a g b) = (∑ b, g b) + 1 := by
  simp [incrementCount, Finset.sum_add_distrib]

theorem sum_decrementCount (a : α) (g : α → ℕ) (ha : 0 < g a) :
    (∑ b, decrementCount a g b) + 1 = ∑ b, g b := by
  rw [← sum_incrementCount, increment_decrementCount a g ha]

theorem sum_wordCounts (w : List α) : (∑ a, wordCounts w a) = w.length := by
  induction w with
  | nil => simp [wordCounts]
  | cons a w ih => rw [wordCounts_cons, sum_incrementCount, ih, List.length_cons]

theorem iidCountLaw_support_total (p : PMF α) (n : ℕ) (g : α → ℕ)
    (hg : g ∈ (iidCountLaw p n).support) : (∑ a, g a) = n := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff wordCounts (iidList p n) g).mp hg
  rw [sum_wordCounts, iidList_support_length p n w hw]

theorem iidCountLaw_apply_eq_zero (p : PMF α) (n : ℕ) (g : α → ℕ)
    (hg : (∑ a, g a) ≠ n) : iidCountLaw p n g = 0 := by
  by_contra hn
  exact hg (iidCountLaw_support_total p n g hn)

end ProbabilityPowering

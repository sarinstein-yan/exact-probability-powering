import ProbabilityPowering.CFTPEvents
import ProbabilityPowering.NatTailExpectation

set_option autoImplicit false

/-! # The actual known-binary absorbing walk

State i in {0,...,L} is the shifted signed position. For the paper's
threshold k, L=2*k and the initial state is k. Input 0 moves upward and
input 1 downward; boundary states are absorbing. The time retains infinity
until an actual boundary is reached.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped Classical ENNReal

def binaryWalkBoundary (L : ℕ) (i : Fin (L + 1)) : Prop :=
  i.val = 0 ∨ i.val = L

def binaryWalkStep (L : ℕ) (i : Fin (L + 1)) (x : Fin 2) : Fin (L + 1) :=
  if h : binaryWalkBoundary L i then i
  else if x = 0 then ⟨i.val + 1, by
    have hi := i.isLt
    simp only [binaryWalkBoundary, not_or] at h
    omega⟩
  else ⟨i.val - 1, by have hi := i.isLt; omega⟩

theorem binaryWalkStep_boundary (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) (x : Fin 2) : binaryWalkStep L i x = i := by
  simp [binaryWalkStep, hi]

theorem binaryWalkStep_up (L : ℕ) (i : Fin (L + 1))
    (hi : ¬ binaryWalkBoundary L i) : (binaryWalkStep L i 0).val = i.val + 1 := by
  simp [binaryWalkStep, hi]

theorem binaryWalkStep_down (L : ℕ) (i : Fin (L + 1))
    (hi : ¬ binaryWalkBoundary L i) : (binaryWalkStep L i 1).val = i.val - 1 := by
  simp [binaryWalkStep, hi]

def binaryWalkRun (L : ℕ) : Fin (L + 1) → List (Fin 2) → Fin (L + 1)
  | i, [] => i
  | i, x :: xs => binaryWalkRun L (binaryWalkStep L i x) xs

@[simp] theorem binaryWalkRun_nil (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkRun L i [] = i := rfl

@[simp] theorem binaryWalkRun_cons (L : ℕ) (i : Fin (L + 1))
    (x : Fin 2) (xs : List (Fin 2)) :
    binaryWalkRun L i (x :: xs) = binaryWalkRun L (binaryWalkStep L i x) xs := rfl

theorem binaryWalkRun_append (L : ℕ) (i : Fin (L + 1)) (xs ys : List (Fin 2)) :
    binaryWalkRun L i (xs ++ ys) = binaryWalkRun L (binaryWalkRun L i xs) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, binaryWalkRun_cons, ih]

theorem binaryWalkRun_boundary (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) (xs : List (Fin 2)) : binaryWalkRun L i xs = i := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [binaryWalkRun_cons, binaryWalkStep_boundary L i hi, ih]

def binaryWalkPosition (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) (n : ℕ) :
    Fin (L + 1) := binaryWalkRun L i (samples ω n)

@[simp] theorem binaryWalkPosition_zero (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) :
    binaryWalkPosition L i ω 0 = i := rfl

theorem binaryWalkPosition_succ (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) (n : ℕ) :
    binaryWalkPosition L i ω (n + 1) = binaryWalkStep L (binaryWalkPosition L i ω n) (ω n) := by
  simp only [binaryWalkPosition, samples_succ, binaryWalkRun_append,
    binaryWalkRun_cons, binaryWalkRun_nil]

theorem binaryWalkPosition_head (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) (n : ℕ) :
    binaryWalkPosition L i ω (n + 1) =
      binaryWalkPosition L (binaryWalkStep L i (ω 0)) (shiftStream ω 1) n := by
  have hs : samples ω (n + 1) = ω 0 :: samples (shiftStream ω 1) n := by
    apply List.ext_getElem
    · simp [samples]
    · intro j hj hj'
      cases j with
      | zero => simp [samples]
      | succ j => simp [samples, shiftStream, Nat.add_comm]
  simp only [binaryWalkPosition, hs, binaryWalkRun_cons]

theorem binaryWalkPosition_absorbing (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2)
    {n m : ℕ} (hnm : n ≤ m) (hn : binaryWalkBoundary L (binaryWalkPosition L i ω n)) :
    binaryWalkPosition L i ω m = binaryWalkPosition L i ω n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [binaryWalkPosition_succ, ih, binaryWalkStep_boundary L _ hn]

def binaryWalkTime (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) : WithTop ℕ :=
  if h : ∃ n, binaryWalkBoundary L (binaryWalkPosition L i ω n)
  then (Nat.find h : ℕ) else ⊤

theorem binaryWalkTime_le_iff (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) (n : ℕ) :
    binaryWalkTime L i ω ≤ (n : ℕ) ↔ binaryWalkBoundary L (binaryWalkPosition L i ω n) := by
  unfold binaryWalkTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      rw [binaryWalkPosition_absorbing L i ω hn (Nat.find_spec h)]
      exact Nat.find_spec h
    · exact Nat.find_min' h
  · have hn : ¬ binaryWalkBoundary L (binaryWalkPosition L i ω n) := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem binaryWalkTime_gt_iff (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) (n : ℕ) :
    (n : WithTop ℕ) < binaryWalkTime L i ω ↔
      ¬ binaryWalkBoundary L (binaryWalkPosition L i ω n) := by
  rw [lt_iff_not_ge, binaryWalkTime_le_iff]

theorem binaryWalkTime_boundary (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) (ω : ℕ → Fin 2) : binaryWalkTime L i ω = 0 := by
  exact le_antisymm ((binaryWalkTime_le_iff L i ω 0).mpr hi) bot_le

theorem binaryWalkRun_up_count_bound (L : ℕ) (i : Fin (L + 1)) (xs : List (Fin 2)) :
    (binaryWalkRun L i xs).val ≤ i.val + xs.count 0 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    have h := ih (binaryWalkStep L i x)
    simp only [binaryWalkRun_cons, List.count_cons]
    by_cases hb : binaryWalkBoundary L i
    · rw [binaryWalkStep_boundary L i hb] at h ⊢
      omega
    · have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl
      · rw [binaryWalkStep_up L i hb] at h
        simp only [beq_self_eq_true, ↓reduceIte]; omega
      · rw [binaryWalkStep_down L i hb] at h
        norm_num at ⊢; omega

theorem binaryWalkRun_down_count_bound (L : ℕ) (i : Fin (L + 1)) (xs : List (Fin 2)) :
    i.val ≤ (binaryWalkRun L i xs).val + xs.count 1 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    have h := ih (binaryWalkStep L i x)
    simp only [binaryWalkRun_cons, List.count_cons]
    by_cases hb : binaryWalkBoundary L i
    · rw [binaryWalkStep_boundary L i hb] at h ⊢
      omega
    · have hi : 0 < i.val := by simp only [binaryWalkBoundary, not_or] at hb; omega
      have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl
      · rw [binaryWalkStep_up L i hb] at h
        norm_num at ⊢; omega
      · rw [binaryWalkStep_down L i hb] at h
        simp only [beq_self_eq_true, ↓reduceIte]; omega

theorem binaryWalk_returned_multiplicity (k : ℕ) (xs : List (Fin 2)) :
    ((binaryWalkRun (2 * k) ⟨k, by omega⟩ xs).val = 2 * k → k ≤ xs.count 0) ∧
    ((binaryWalkRun (2 * k) ⟨k, by omega⟩ xs).val = 0 → k ≤ xs.count 1) := by
  have hu := binaryWalkRun_up_count_bound (2 * k) ⟨k, by omega⟩ xs
  have hd := binaryWalkRun_down_count_bound (2 * k) ⟨k, by omega⟩ xs
  constructor <;> intro h <;> simp only [h] at hu hd <;> omega

local instance : MeasurableSpace (List (Fin 2)) := ⊤

theorem measurable_binaryWalkPosition (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    Measurable (fun ω => binaryWalkPosition L i ω n) :=
  (measurable_of_countable (binaryWalkRun L i)).comp (measurable_samples_top n)

theorem binaryWalkTime_isStoppingTime (L : ℕ) (i : Fin (L + 1)) :
    IsStoppingTime (sampleFiltration (α := Fin 2)) (binaryWalkTime L i) := by
  intro n
  have he : {ω : ℕ → Fin 2 | binaryWalkTime L i ω ≤ n} =
      (fun ω => samples ω n) ⁻¹' {xs | binaryWalkBoundary L (binaryWalkRun L i xs)} := by
    ext ω
    exact binaryWalkTime_le_iff L i ω n
  change MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → Fin 2 => samples ω n) ⊤]
    {ω | binaryWalkTime L i ω ≤ n}
  rw [he]
  exact ⟨_, trivial, rfl⟩

theorem measurableSet_binaryWalkTime_tail (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) < binaryWalkTime L i ω} := by
  simpa only [Set.compl_setOf, not_le] using
    (measurableSet_of_filtration (binaryWalkTime_isStoppingTime L i n)).compl

end ProbabilityPowering

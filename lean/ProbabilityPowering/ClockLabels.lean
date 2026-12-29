import ProbabilityPowering.PoissonWords

set_option autoImplicit false

/-!
# Counts of labels in the common clock and finite-category projection

Relabeling the observed Poisson word relabels its source law. Any finite set
of selected labels can therefore be retained as separate categories while
all remaining labels are merged into one category. No finite-support
assumption is placed on the original source.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α β : Type*}

theorem iidList_map (p : PMF α) (f : α → β) (n : ℕ) :
    (iidList p n).map (List.map f) = iidList (p.map f) n := by
  induction n with
  | zero => simp [iidList, PMF.pure_map]
  | succ n ih =>
    rw [iidList, PMF.map_bind, iidList, PMF.bind_map]
    congr 1
    funext a
    dsimp only [Function.comp_def]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    rfl

theorem poissonWordLaw_map (p : PMF α) (f : α → β) (t : ℝ≥0) :
    (poissonWordLaw p t).map (List.map f) = poissonWordLaw (p.map f) t := by
  rw [poissonWordLaw, PMF.map_bind, poissonWordLaw]
  congr 1
  funext n
  exact iidList_map p f n

variable [DecidableEq α]

def wordCounts (w : List α) : α → ℕ := fun a => w.count a

def clockLabelCounts (t : ℝ) (z : (ℕ → α) × (ℕ → ℝ)) : α → ℕ :=
  wordCounts (clockWord t z)

def markedCountLaw (p : PMF α) (t : ℝ≥0) : PMF (α → ℕ) :=
  (poissonWordLaw p t).map wordCounts

theorem clockLabelCounts_of_count (t : ℝ) (z : (ℕ → α) × (ℕ → ℝ)) (n : ℕ)
    (hn : clockCount z.2 t = n) (a : α) :
    clockLabelCounts t z a = (samples z.1 n).count a := by
  rw [clockLabelCounts, clockWord_of_count t z n hn]
  rfl

section Measurability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

theorem measurable_clockLabelCounts (t : ℝ) :
    Measurable (clockLabelCounts (α := α) t) :=
  (measurable_of_countable wordCounts).comp (measurable_clockWord t)

theorem clockedOracle_labelCounts_law (p : PMF α) (t : ℝ≥0) :
    (clockedOracleLaw p).map (clockLabelCounts t) = (markedCountLaw p t).toMeasure := by
  change (clockedOracleLaw p).map (wordCounts ∘ clockWord t) = _
  rw [← Measure.map_map (measurable_of_countable wordCounts) (measurable_clockWord t),
    clockedOracle_word_law]
  exact PMF.toMeasure_map wordCounts (poissonWordLaw p t) (measurable_of_countable wordCounts)

theorem clockedCollision_survival_marked_law (p : PMF α) (k : ℕ) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} =
      (markedCountLaw p t).toMeasure (poissonNoCollision k) := by
  rw [clockedCollision_survival_word_law, markedCountLaw,
    PMF.toMeasure_map_apply wordCounts (poissonWordLaw p t) (poissonNoCollision k)
      (measurable_of_countable wordCounts) (measurableSet_poissonNoCollision k)]
  rfl

end Measurability

def lumpLabel (s : Finset α) (a : α) : Option {a // a ∈ s} :=
  if ha : a ∈ s then some ⟨a, ha⟩ else none

@[simp] theorem lumpLabel_eq_some_iff (s : Finset α) (a : {a // a ∈ s}) (b : α) :
    lumpLabel s b = some a ↔ b = a := by
  unfold lumpLabel
  split_ifs with hb
  · rw [Option.some.injEq]
    constructor
    · exact fun h => congrArg Subtype.val h
    · exact fun h => Subtype.ext h
  · constructor
    · intro h
      cases h
    · intro h
      exact False.elim (hb (h ▸ a.property))

@[simp] theorem lumpLabel_eq_none_iff (s : Finset α) (b : α) :
    lumpLabel s b = none ↔ b ∉ s := by
  simp [lumpLabel]

theorem count_map_lumpLabel (s : Finset α) (w : List α) (a : {a // a ∈ s}) :
    (w.map (lumpLabel s)).count (some a) = w.count (a : α) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, lumpLabel_eq_some_iff, ih]

theorem lumped_source_some (p : PMF α) (s : Finset α) (a : {a // a ∈ s}) :
    p.map (lumpLabel s) (some a) = p a := by
  have he (b : α) : (some a = lumpLabel s b) ↔ b = a.val :=
    eq_comm.trans (lumpLabel_eq_some_iff s a b)
  simp only [PMF.map_apply, he]
  exact tsum_ite_eq a.val p

theorem lumped_source_none (p : PMF α) (s : Finset α) :
    p.map (lumpLabel s) none = ∑' a, if a ∈ s then 0 else p a := by
  rw [PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ s <;> simp [lumpLabel, ha]

theorem markedCountLaw_finite_projection (p : PMF α) (s : Finset α) (t : ℝ≥0) :
    (markedCountLaw p t).map (fun n (a : {a // a ∈ s}) => n a) =
      (markedCountLaw (p.map (lumpLabel s)) t).map
        (fun n (a : {a // a ∈ s}) => n (some a)) := by
  rw [markedCountLaw, markedCountLaw, ← poissonWordLaw_map p (lumpLabel s) t]
  simp only [PMF.map_comp]
  congr 1
  funext w a
  simp only [Function.comp_apply, wordCounts, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro b hb
  simp only [Function.comp_apply, beq_iff_eq, lumpLabel_eq_some_iff]

end ProbabilityPowering

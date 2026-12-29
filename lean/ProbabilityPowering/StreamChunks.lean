import ProbabilityPowering.StreamWords
import ProbabilityPowering.ClockGrid

set_option autoImplicit false

/-! # Consecutive finite words cut from one original sample stream -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*}

def wordPrefix (w : ℕ → List α) : ℕ → List α
  | 0 => []
  | n + 1 => wordPrefix w n ++ w n

@[simp] theorem wordPrefix_zero (w : ℕ → List α) : wordPrefix w 0 = [] := rfl

theorem wordPrefix_succ (w : ℕ → List α) (n : ℕ) :
    wordPrefix w (n + 1) = wordPrefix w n ++ w n := rfl

theorem wordPrefix_length (w : ℕ → List α) (n : ℕ) :
    (wordPrefix w n).length = ∑ i ∈ Finset.range n, (w i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPrefix_succ, List.length_append, ih, Finset.sum_range_succ]

theorem wordPrefix_weight (p : α → ℝ≥0∞) (w : ℕ → List α) (n : ℕ) :
    wordWeight p (wordPrefix w n) = ∏ i ∈ Finset.range n, wordWeight p (w i) := by
  induction n with
  | zero => simp [wordPrefix]
  | succ n ih => rw [wordPrefix_succ, wordWeight_append, ih, Finset.prod_range_succ]

theorem mem_prefixEvent_wordPrefix (ω : ℕ → α) (w : ℕ → List α) (n : ℕ) :
    ω ∈ prefixEvent (wordPrefix w n) ↔
      ∀ i < n, samples (shiftStream ω (wordPrefix w i).length) (w i).length = w i := by
  induction n with
  | zero => simp [wordPrefix, prefixEvent]
  | succ n ih =>
    rw [wordPrefix_succ, mem_prefixEvent_append, ih, mem_prefixEvent_iff]
    constructor
    · rintro ⟨h, hn⟩ i hi
      by_cases hin : i < n
      · exact h i hin
      · have hie : i = n := by omega
        simpa only [hie] using hn
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

def sampleChunk (ω : ℕ → α) (m : ℕ → ℕ) (i : ℕ) : List α :=
  samples (shiftStream ω (m i)) (m (i + 1) - m i)

theorem sampleChunk_length (ω : ℕ → α) (m : ℕ → ℕ) (i : ℕ) :
    (sampleChunk ω m i).length = m (i + 1) - m i := samples_length _ _

theorem cuts_eq_wordPrefix_length (m : ℕ → ℕ) (hm : Monotone m) (hm0 : m 0 = 0)
    (w : ℕ → List α) (n : ℕ) (h : ∀ i < n, m (i + 1) - m i = (w i).length) :
    m n = (wordPrefix w n).length := by
  induction n with
  | zero => simp [hm0]
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    have hmn : m n ≤ m (n + 1) := hm (Nat.le_succ n)
    rw [wordPrefix_succ, List.length_append]
    omega

theorem sampleChunks_eq_iff (ω : ℕ → α) (m : ℕ → ℕ) (hm : Monotone m) (hm0 : m 0 = 0)
    (w : ℕ → List α) (n : ℕ) :
    (∀ i < n, sampleChunk ω m i = w i) ↔
      ω ∈ prefixEvent (wordPrefix w n) ∧
        ∀ i < n, m (i + 1) - m i = (w i).length := by
  constructor
  · intro h
    have hl : ∀ i < n, m (i + 1) - m i = (w i).length := by
      intro i hi
      simpa only [sampleChunk_length] using congrArg List.length (h i hi)
    refine ⟨(mem_prefixEvent_wordPrefix ω w n).mpr ?_, hl⟩
    intro i hi
    have hmwi := cuts_eq_wordPrefix_length m hm hm0 w i (fun j hj => hl j (by omega))
    have hh := h i hi
    rw [sampleChunk, hl i hi, hmwi] at hh
    exact hh
  · rintro ⟨hw, hl⟩
    intro i hi
    have hmwi := cuts_eq_wordPrefix_length m hm hm0 w i (fun j hj => hl j (by omega))
    rw [sampleChunk, hl i hi, hmwi]
    exact (mem_prefixEvent_wordPrefix ω w n).mp hw i hi

theorem arrivalNumber_zero {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) :
    arrivalNumber 0 ξ = 0 := by
  apply arrivalNumber_of_count
  apply (clockCount_eq_iff (fun i => (hξ.1 i).le) (t := 0) le_rfl 0).mpr
  simp only [clockPrefix_zero, le_refl, true_and, clockPrefix_succ, zero_add]
  exact hξ.1 0

theorem arrivalNumber_monotone {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) :
    Monotone (fun t : ℝ≥0 => arrivalNumber t ξ) := by
  intro s t hst
  change arrivalNumber s ξ ≤ arrivalNumber t ξ
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ s
  obtain ⟨m, hm⟩ := clockCount_exists_eq hξ t
  have hsn := (clockCount_eq_iff (fun i => (hξ.1 i).le) s.coe_nonneg n).mp hn
  have hge : (n : WithTop ℕ) ≤ clockCount ξ t :=
    (clockCount_ge_iff (fun i => (hξ.1 i).le) t.coe_nonneg n).mpr (hsn.1.trans hst)
  rw [hm] at hge
  rw [arrivalNumber_of_count hn, arrivalNumber_of_count hm]
  exact_mod_cast hge

def clockGridWord (t : ℕ → ℝ≥0) (i : ℕ) (z : (ℕ → α) × (ℕ → ℝ)) : List α :=
  sampleChunk z.1 (fun r => arrivalNumber (t r) z.2) i

theorem clockGridWord_length (t : ℕ → ℝ≥0) (i : ℕ) (z : (ℕ → α) × (ℕ → ℝ)) :
    (clockGridWord t i z).length = clockGridIncrement t i z.2 := sampleChunk_length _ _ _

theorem clockGridWords_eq_iff (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) (w : ℕ → List α) (n : ℕ) :
    (∀ i < n, clockGridWord t i z = w i) ↔
      z.1 ∈ prefixEvent (wordPrefix w n) ∧
        ∀ i < n, clockGridIncrement t i z.2 = (w i).length := by
  have hm := (arrivalNumber_monotone hξ).comp ht
  have hm0 : arrivalNumber (t 0) z.2 = 0 := by rw [ht0]; exact arrivalNumber_zero hξ
  exact sampleChunks_eq_iff z.1 _ hm hm0 w n

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance streamChunksListMeasurable : MeasurableSpace (List α) := ⊤

omit [Countable α] [MeasurableSingletonClass α] in
theorem measurable_shiftStream (n : ℕ) : Measurable (fun ω : ℕ → α => shiftStream ω n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (n + i))

theorem measurable_clockGridWord (t : ℕ → ℝ≥0) (i : ℕ) :
    Measurable (clockGridWord (α := α) t i) := by
  have hs : Measurable (fun z : (ℕ → α) × (ℕ × ℕ) =>
      samples (shiftStream z.1 z.2.1) z.2.2) :=
    measurable_from_prod_countable_left (fun v =>
      (measurable_samples_top v.2).comp (measurable_shiftStream v.1))
  exact hs.comp (measurable_fst.prodMk
    (((measurable_arrivalNumber (t i)).comp measurable_snd).prodMk
      ((measurable_clockGridIncrement t i).comp measurable_snd)))

end ProbabilityPowering

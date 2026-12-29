import ProbabilityPowering.StreamLaw

set_option autoImplicit false

/-!
# Independent restart for a finite-word decoder

A decoder consumes a finite prefix and is unchanged by replacing the unused
tail. Repeated decoding of one IID oracle therefore gives IID decoded words.
This construction preserves every consumed observation, with no hidden padding.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α β : Type*}

structure PrefixDecoder (α β : Type*) where
  word : β → List α
  read : (ℕ → α) → β
  read_prefix : ∀ ω, ω ∈ prefixEvent (word (read ω))
  read_of_prefix : ∀ ω b, ω ∈ prefixEvent (word b) → read ω = b

namespace PrefixDecoder

variable (D : PrefixDecoder α β)

theorem read_eq_iff (ω : ℕ → α) (b : β) :
    D.read ω = b ↔ ω ∈ prefixEvent (D.word b) := by
  constructor
  · intro h
    simpa only [h] using D.read_prefix ω
  · exact D.read_of_prefix ω b

theorem prefix_disjoint :
    Pairwise (fun a b : β => Disjoint (prefixEvent (D.word a)) (prefixEvent (D.word b))) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro ω ha hb
  exact hab ((D.read_of_prefix ω a ha).symm.trans (D.read_of_prefix ω b hb))

theorem prefix_union : (⋃ b, prefixEvent (D.word b)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro ω
  exact Set.mem_iUnion.mpr ⟨D.read ω, D.read_prefix ω⟩

def after (ω : ℕ → α) : ℕ → α := shiftStream ω (D.word (D.read ω)).length

def decode (D : PrefixDecoder α β) : (ℕ → α) → ℕ → β
  | ω, 0 => D.read ω
  | ω, n + 1 => decode D (D.after ω) n

def words (bs : List β) : List α := (bs.map D.word).flatten

theorem decode_samples_succ (ω : ℕ → α) (n : ℕ) :
    samples (D.decode ω) (n + 1) =
      D.read ω :: samples (D.decode (D.after ω)) n := by
  simp [samples, List.ofFn_succ, decode]

theorem decode_samples_iff (ω : ℕ → α) (bs : List β) :
    samples (D.decode ω) bs.length = bs ↔ ω ∈ prefixEvent (D.words bs) := by
  induction bs generalizing ω with
  | nil => simp [words, prefixEvent]
  | cons b bs ih =>
    rw [List.length_cons, D.decode_samples_succ, List.cons.injEq]
    change _ ↔ ω ∈ prefixEvent (D.word b ++ D.words bs)
    rw [mem_prefixEvent_append]
    constructor
    · rintro ⟨hr, hs⟩
      refine ⟨(D.read_eq_iff ω b).mp hr, ?_⟩
      have h := (ih (D.after ω)).mp hs
      simpa only [after, hr] using h
    · rintro ⟨hp, hs⟩
      have hr := D.read_of_prefix ω b hp
      refine ⟨hr, (ih (D.after ω)).mpr ?_⟩
      simpa only [after, hr] using hs

section Probability

variable [Countable β] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem tsum_wordWeight (p : PMF α) : (∑' b, wordWeight p (D.word b)) = 1 := by
  simp_rw [← iidStream_prefixEvent p]
  rw [← measure_iUnion D.prefix_disjoint (fun b => measurableSet_prefixEvent (D.word b)),
    D.prefix_union, measure_univ]

def law (p : PMF α) : PMF β :=
  ⟨fun b => wordWeight p (D.word b), by
    rw [← D.tsum_wordWeight p]
    exact ENNReal.summable.hasSum⟩

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
@[simp] theorem law_apply (p : PMF α) (b : β) :
    D.law p b = wordWeight p (D.word b) := rfl

omit [MeasurableSingletonClass β] in
theorem measurable_read : Measurable D.read := by
  apply measurable_to_countable'
  intro b
  have he : D.read ⁻¹' {b} = prefixEvent (D.word b) := by
    ext ω
    exact D.read_eq_iff ω b
  rw [he]
  exact measurableSet_prefixEvent (D.word b)

theorem read_law (p : PMF α) :
    (iidStream p).map D.read = (D.law p).toMeasure := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply D.measurable_read (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  have he : D.read ⁻¹' {b} = prefixEvent (D.word b) := by
    ext ω
    exact D.read_eq_iff ω b
  rw [he, iidStream_prefixEvent, D.law_apply]

theorem measurable_after : Measurable D.after := by
  apply measurable_pi_iff.mpr
  intro i
  have hev : Measurable (fun u : (ℕ → α) × ℕ => u.1 u.2) :=
    measurable_from_prod_countable_left (fun j => measurable_pi_apply j)
  have hi : Measurable (fun ω : ℕ → α => (D.word (D.read ω)).length + i) :=
    (measurable_of_countable (fun b : β => (D.word b).length + i)).comp D.measurable_read
  exact hev.comp (measurable_id.prodMk hi)

theorem measurable_decode : Measurable D.decode := by
  apply measurable_pi_iff.mpr
  intro n
  induction n with
  | zero => exact D.measurable_read
  | succ n ih => exact ih.comp D.measurable_after

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem words_weight (p : PMF α) (bs : List β) :
    wordWeight p (D.words bs) = wordWeight (D.law p) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change wordWeight p (D.word b ++ D.words bs) = _
    rw [wordWeight_append, ih, wordWeight_cons, D.law_apply]

local instance : MeasurableSpace (List β) := ⊤

theorem decode_samples_law (p : PMF α) (n : ℕ) :
    (iidStream p).map (fun ω => samples (D.decode ω) n) =
      (iidList (D.law p) n).toMeasure := by
  apply Measure.ext_of_singleton
  intro bs
  have hm : Measurable (fun ω : ℕ → α => samples (D.decode ω) n) :=
    (measurable_samples_top n).comp D.measurable_decode
  rw [Measure.map_apply hm (measurableSet_singleton bs),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton bs), iidList_apply]
  by_cases hn : bs.length = n
  · rw [if_pos hn]
    have he : (fun ω => samples (D.decode ω) n) ⁻¹' {bs} =
        prefixEvent (D.words bs) := by
      ext ω
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, hn] using D.decode_samples_iff ω bs
    rw [he, iidStream_prefixEvent, D.words_weight]
  · rw [if_neg hn]
    have he : (fun ω => samples (D.decode ω) n) ⁻¹' {bs} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hl := congrArg List.length hω
      exact hn (by simpa using hl.symm)
    rw [he, measure_empty]

theorem decode_law (p : PMF α) :
    (iidStream p).map D.decode = iidStream (D.law p) := by
  apply eq_iidStream_of_samples_law
  intro n
  rw [Measure.map_map (measurable_samples_top n) D.measurable_decode]
  exact D.decode_samples_law p n

end Probability
end PrefixDecoder
end ProbabilityPowering

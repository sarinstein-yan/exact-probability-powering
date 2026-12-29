import ProbabilityPowering.SampleStream

set_option autoImplicit false

/-!
# First-collision stopping events

Legal blocks are exactly the finite prefixes at which a label first reaches
the threshold. Their disjoint cylinder events exhaust the IID stream almost
surely. Consequently the block weights form a probability mass function.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

namespace CollisionBlock

instance [Countable α] : Countable (CollisionBlock α k) :=
  Function.Injective.countable (f := fun B : CollisionBlock α k => (B.history, B.winner))
    (fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem mem_prefixEvent_word_iff (B : CollisionBlock α k) (ω : ℕ → α) :
    ω ∈ prefixEvent B.word ↔
      samples ω B.history.length = B.history ∧ ω B.history.length = B.winner := by
  rw [mem_prefixEvent_iff, word_length, samples_succ]
  constructor
  · intro h
    have hi := List.append_inj h (samples_length ω B.history.length)
    exact ⟨hi.1, by simpa using hi.2⟩
  · rintro ⟨hh, hw⟩
    simp only [hh, hw, word]

theorem eq_of_common_prefix (B C : CollisionBlock α k) (ω : ℕ → α)
    (hB : ω ∈ prefixEvent B.word) (hC : ω ∈ prefixEvent C.word) : B = C := by
  have notlt (D E : CollisionBlock α k) (hD : ω ∈ prefixEvent D.word)
      (hE : ω ∈ prefixEvent E.word) : ¬D.history.length < E.history.length := by
    intro hlen
    have hfull := (mem_prefixEvent_iff ω D.word).mp hD
    have hhist := ((E.mem_prefixEvent_word_iff ω).mp hE).1
    have hc := samples_count_mono ω D.winner
      (show D.word.length ≤ E.history.length by rw [word_length]; omega)
    dsimp at hc
    rw [hfull, hhist, D.count_word_winner] at hc
    exact (Nat.not_le.mpr (E.below D.winner)) hc
  have hlen : B.history.length = C.history.length := by
    have h₁ := notlt B C hB hC
    have h₂ := notlt C B hC hB
    omega
  obtain ⟨hbh, hbw⟩ := (B.mem_prefixEvent_word_iff ω).mp hB
  obtain ⟨hch, hcw⟩ := (C.mem_prefixEvent_word_iff ω).mp hC
  apply ext
  · rw [← hbh, ← hch, hlen]
  · rw [← hbw, ← hcw, hlen]

theorem prefixEvents_pairwise_disjoint :
    Pairwise (fun B C : CollisionBlock α k => Disjoint (prefixEvent B.word)
      (prefixEvent C.word)) := by
  intro B C hBC
  apply Set.disjoint_left.mpr
  intro ω hB hC
  exact hBC (eq_of_common_prefix B C ω hB hC)

end CollisionBlock

theorem exists_collisionBlock_of_reaches (ω : ℕ → α) (hk : 0 < k)
    (h : ∃ n a, k ≤ (samples ω n).count a) :
    ∃ B : CollisionBlock α k, ω ∈ prefixEvent B.word := by
  classical
  let m := Nat.find h
  have hreach : ∃ a, k ≤ (samples ω m).count a := Nat.find_spec h
  have hm : m ≠ 0 := by
    intro hm
    obtain ⟨a, ha⟩ := hreach
    simp only [hm, samples_zero, List.count_nil] at ha
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hbelow : ∀ a, (samples ω n).count a < k := by
    intro a
    have hmin := Nat.find_min h (show n < m by omega)
    exact Nat.lt_of_not_ge (fun ha => hmin ⟨a, ha⟩)
  have hwin : (samples ω n).count (ω n) + 1 = k := by
    obtain ⟨a, ha⟩ := hreach
    rw [hn, samples_succ, List.count_append] at ha
    by_cases heq : a = ω n
    · subst a
      simp only [List.count_singleton_self] at ha
      have hb := hbelow (ω n)
      omega
    · have hzero : List.count a [ω n] = 0 := by simp [Ne.symm heq]
      rw [hzero, Nat.add_zero] at ha
      exact False.elim ((Nat.not_le.mpr (hbelow a)) ha)
  let B : CollisionBlock α k := ⟨samples ω n, ω n, hwin, hbelow⟩
  refine ⟨B, (B.mem_prefixEvent_word_iff ω).mpr ?_⟩
  simp [B]

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] in
theorem iidStream_ae_collisionBlock (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, ∃ B : CollisionBlock α k, ω ∈ prefixEvent B.word := by
  filter_upwards [iidStream_ae_reaches p k] with ω hω
  exact exists_collisionBlock_of_reaches ω hk hω

theorem iidStream_collisionBlock_union (p : PMF α) (hk : 0 < k) :
    iidStream p (⋃ B : CollisionBlock α k, prefixEvent B.word) = 1 := by
  have hm : MeasurableSet (⋃ B : CollisionBlock α k, prefixEvent B.word) :=
    MeasurableSet.iUnion (fun B => measurableSet_prefixEvent B.word)
  apply (mem_ae_iff_prob_eq_one hm).mp
  filter_upwards [iidStream_ae_collisionBlock p hk] with ω hω
  exact Set.mem_iUnion.mpr hω

theorem tsum_blockMass_eq_one_of_measurable (p : PMF α) (hk : 0 < k) :
    (∑' B : CollisionBlock α k, blockMass p B) = 1 := by
  calc
    (∑' B : CollisionBlock α k, blockMass p B) =
        ∑' B : CollisionBlock α k, iidStream p (prefixEvent B.word) := by
      apply tsum_congr
      intro B
      exact (iidStream_prefixEvent p B.word).symm
    _ = iidStream p (⋃ B : CollisionBlock α k, prefixEvent B.word) :=
      (measure_iUnion CollisionBlock.prefixEvents_pairwise_disjoint
        (fun B => measurableSet_prefixEvent B.word)).symm
    _ = 1 := iidStream_collisionBlock_union p hk

end Probability

section Countable

variable [Countable α]

theorem tsum_blockMass_eq_one (p : PMF α) (hk : 0 < k) :
    (∑' B : CollisionBlock α k, blockMass p B) = 1 := by
  letI : MeasurableSpace α := ⊤
  exact tsum_blockMass_eq_one_of_measurable p hk

def collisionBlockLaw (p : PMF α) (k : ℕ) (hk : 0 < k) : PMF (CollisionBlock α k) :=
  ⟨blockMass p, by
    rw [← tsum_blockMass_eq_one p hk]
    exact ENNReal.summable.hasSum⟩

@[simp] theorem collisionBlockLaw_apply (p : PMF α) (hk : 0 < k)
    (B : CollisionBlock α k) : collisionBlockLaw p k hk B = blockMass p B := rfl

theorem collisionKernel_stochastic (p : PMF α) (hk : 0 < k) (x : α) :
    (∑' y, collisionKernel p k x y) = 1 := by
  rw [collisionKernel_rowSum, tsum_blockMass_eq_one p hk]

theorem collisionKernel_invariant (p : PMF α) (hk : 0 < k) (y : α) :
    (∑' x, powered p k hk x * collisionKernel p k x y) = powered p k hk y :=
  collisionKernel_invariant_of_blockMass_one p k hk (tsum_blockMass_eq_one p hk) y

end Countable

end ProbabilityPowering

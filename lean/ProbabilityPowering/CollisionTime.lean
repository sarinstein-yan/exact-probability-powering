import ProbabilityPowering.CollisionStopping
import Mathlib.Probability.Process.Stopping

set_option autoImplicit false

/-!
# The collision time as a causal, possibly infinite stopping time

The time counts oracle calls, including the threshold-crossing observation.
At time n the filtration contains exactly the first n observations. Infinity
is retained on nonterminating streams; finiteness is proved almost surely.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

def collisionTime (k : ℕ) (ω : ℕ → α) : WithTop ℕ :=
  if h : ∃ n a, k ≤ (samples ω n).count a then (Nat.find h : WithTop ℕ) else ⊤

theorem collisionTime_le_iff (ω : ℕ → α) (k n : ℕ) :
    collisionTime k ω ≤ n ↔ ∃ a, k ≤ (samples ω n).count a := by
  classical
  unfold collisionTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      obtain ⟨a, ha⟩ := Nat.find_spec h
      exact ⟨a, ha.trans (samples_count_mono ω a hn)⟩
    · exact fun hn => Nat.find_min' h hn
  · have hn : ¬ ∃ a, k ≤ (samples ω n).count a := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem collisionTime_ne_top_iff (ω : ℕ → α) (k : ℕ) :
    collisionTime k ω ≠ ⊤ ↔ ∃ n a, k ≤ (samples ω n).count a := by
  classical
  unfold collisionTime
  split_ifs with h <;> simp [h]

theorem collisionTime_eq_block_length (B : CollisionBlock α k) (ω : ℕ → α)
    (hB : ω ∈ prefixEvent B.word) : collisionTime k ω = B.word.length := by
  have hfull := (mem_prefixEvent_iff ω B.word).mp hB
  have hhist := ((B.mem_prefixEvent_word_iff ω).mp hB).1
  have hex : ∃ n a, k ≤ (samples ω n).count a :=
    ⟨B.word.length, B.winner, by rw [hfull, B.count_word_winner]⟩
  have hle : Nat.find hex ≤ B.word.length :=
    Nat.find_min' hex ⟨B.winner, by rw [hfull, B.count_word_winner]⟩
  have hge : B.word.length ≤ Nat.find hex := by
    by_contra! hlt
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    have hc := samples_count_mono ω a
      (show Nat.find hex ≤ B.history.length by rw [B.word_length] at hlt; omega)
    dsimp at hc
    rw [hhist] at hc
    exact (Nat.not_le.mpr (B.below a)) (ha.trans hc)
  simp only [collisionTime, dif_pos hex, Nat.le_antisymm hle hge]

omit [DecidableEq α] in
theorem samples_take (ω : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    (samples ω n).take m = samples ω m := by
  apply List.ext_getElem (by simp [Nat.min_eq_left hmn])
  intro i hi hi'
  simp [samples]

section Measurability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [DecidableEq α] in
theorem measurable_samples_top (n : ℕ) :
    @Measurable (ℕ → α) (List α) _ ⊤ (fun ω => samples ω n) := by
  letI : MeasurableSpace (List α) := ⊤
  apply measurable_to_countable'
  intro w
  by_cases hw : w.length = n
  · have heq : (fun ω : ℕ → α => samples ω n) ⁻¹' {w} = prefixEvent w := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_prefixEvent_iff, hw]
    rw [heq]
    exact measurableSet_prefixEvent w
  · have heq : (fun ω : ℕ → α => samples ω n) ⁻¹' {w} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hl := congrArg List.length hω
      exact hw (by simpa using hl.symm)
    rw [heq]
    exact MeasurableSet.empty

def sampleFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq := fun n => MeasurableSpace.comap (fun ω : ℕ → α => samples ω n) ⊤
  mono' := by
    intro m n hmn
    have heq : (fun ω : ℕ → α => samples ω m) =
        List.take m ∘ (fun ω : ℕ → α => samples ω n) :=
      funext (fun ω => (samples_take ω hmn).symm)
    dsimp only
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' := fun n => (measurable_samples_top n).comap_le

theorem collisionTime_isStoppingTime (k : ℕ) :
    IsStoppingTime (sampleFiltration (α := α)) (collisionTime k) := by
  intro n
  have heq : {ω : ℕ → α | collisionTime k ω ≤ n} =
      (fun ω => samples ω n) ⁻¹' {w | ∃ a, k ≤ w.count a} := by
    ext ω
    exact collisionTime_le_iff ω k n
  change MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → α => samples ω n) ⊤]
    {ω | collisionTime k ω ≤ n}
  rw [heq]
  exact ⟨{w : List α | ∃ a, k ≤ w.count a}, trivial, rfl⟩

omit [Countable α] in
theorem iidStream_ae_collisionTime_finite (p : PMF α) (k : ℕ) :
    ∀ᵐ ω ∂iidStream p, collisionTime k ω ≠ ⊤ := by
  filter_upwards [iidStream_ae_reaches p k] with ω hω
  exact (collisionTime_ne_top_iff ω k).mpr hω

end Measurability
end ProbabilityPowering

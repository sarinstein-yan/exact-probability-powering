import ProbabilityPowering.BlockSupport
import ProbabilityPowering.IIDList

set_option autoImplicit false

/-!
# Constant collision maps and qualitative coalescence

A block of k copies of one positive-mass label has positive probability and
defines a constant map. An IID sequence of blocks therefore almost surely
contains a constant map after finitely many requests. This qualitative argument
is not the support-independent quantitative bound in the paper.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

namespace CollisionBlock

def constant (a : α) (k : ℕ) (hk : 0 < k) : CollisionBlock α k where
  history := List.replicate (k - 1) a
  winner := a
  count_winner := by simp; omega
  below := by
    intro x
    by_cases hx : x = a
    · subst x
      simp only [List.count_replicate_self]
      omega
    · simp [List.count_replicate, Ne.symm hx, hk]

theorem word_constant (a : α) (hk : 0 < k) :
    (constant a k hk).word = List.replicate k a := by
  have hn : k - 1 + 1 = k := by omega
  calc
    (constant a k hk).word = List.replicate (k - 1 + 1) a := by
      simp [word, constant, List.replicate_add]
    _ = _ := by rw [hn]

theorem constant_exempt (a : α) (hk : 0 < k) :
    (constant a k hk).toCollisionMap.exempt = ∅ := by
  ext x
  simp +contextual [toCollisionMap, constant]

theorem eval_constant (a : α) (hk : 0 < k) (x : α) :
    (constant a k hk).toCollisionMap.eval x = a := by
  exact (constant a k hk).toCollisionMap.eval_of_not_mem
    (by rw [constant_exempt]; simp)

end CollisionBlock

omit [DecidableEq α] in
theorem wordWeight_replicate (p : α → ℝ≥0∞) (a : α) (n : ℕ) :
    wordWeight p (List.replicate n a) = p a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ, mul_comm]

theorem blockMass_constant (p : PMF α) (a : α) (hk : 0 < k) :
    blockMass p (CollisionBlock.constant a k hk) = p a ^ k := by
  rw [blockMass, CollisionBlock.word_constant, wordWeight_replicate]

theorem CollisionMap.backward_constant_of_member (Fs : List (CollisionMap α))
    (F : CollisionMap α) (hF : F ∈ Fs) (a : α) (hconst : ∀ x, F.eval x = a) :
    ∃ c, ∀ x, CollisionMap.backward Fs x = c := by
  obtain ⟨As, Bs, hFs⟩ := List.append_of_mem hF
  rw [hFs]
  refine ⟨CollisionMap.backward As a, ?_⟩
  intro x
  simp only [CollisionMap.backward_append, Function.comp_apply,
    CollisionMap.backward_cons, hconst]

instance : MeasurableSpace (CollisionBlock α k) := ⊤

theorem iidBlocks_ae_coalescence [Countable α] (p : PMF α) (hk : 0 < k) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk), ∃ n, 0 < n ∧
      ∃ c, ∀ x, CollisionMap.backward
        ((samples σ n).map CollisionBlock.toCollisionMap) x = c := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hmass : collisionBlockLaw p k hk (CollisionBlock.constant a k hk) ≠ 0 := by
    rw [collisionBlockLaw_apply, blockMass_constant]
    exact pow_ne_zero _ ha
  filter_upwards [iidStream_ae_frequently (collisionBlockLaw p k hk)
    (CollisionBlock.constant a k hk) hmass] with σ hσ
  obtain ⟨n, hn⟩ := hσ.exists
  have hmem : CollisionBlock.constant a k hk ∈ samples σ (n + 1) := by
    simp only [samples, List.mem_ofFn]
    exact ⟨⟨n, Nat.lt_succ_self n⟩, hn⟩
  refine ⟨n + 1, Nat.zero_lt_succ n, ?_⟩
  apply CollisionMap.backward_constant_of_member _
    (CollisionBlock.constant a k hk).toCollisionMap
    (List.mem_map.mpr ⟨_, hmem, rfl⟩) a
  exact CollisionBlock.eval_constant a hk

end ProbabilityPowering

import ProbabilityPowering.CollisionTime

set_option autoImplicit false

/-! # Concatenated observation words and successive block boundaries -/

namespace ProbabilityPowering

variable {α : Type*}

def shiftStream (ω : ℕ → α) (n : ℕ) : ℕ → α := fun i => ω (n + i)

@[simp] theorem shiftStream_zero (ω : ℕ → α) : shiftStream ω 0 = ω := by
  funext i
  simp [shiftStream]

theorem shiftStream_add (ω : ℕ → α) (n m : ℕ) :
    shiftStream (shiftStream ω n) m = shiftStream ω (n + m) := by
  funext i
  simp [shiftStream, Nat.add_assoc]

theorem samples_add (ω : ℕ → α) (n m : ℕ) :
    samples ω (n + m) = samples ω n ++ samples (shiftStream ω n) m := by
  exact List.ofFn_add

theorem mem_prefixEvent_append (ω : ℕ → α) (v w : List α) :
    ω ∈ prefixEvent (v ++ w) ↔
      ω ∈ prefixEvent v ∧ shiftStream ω v.length ∈ prefixEvent w := by
  simp only [mem_prefixEvent_iff, List.length_append, samples_add]
  constructor
  · intro h
    exact List.append_inj h (samples_length ω v.length)
  · rintro ⟨hv, hw⟩
    rw [hv, hw]

variable [DecidableEq α] {k : ℕ}

def blockWords (Bs : List (CollisionBlock α k)) : List α :=
  (Bs.map CollisionBlock.word).flatten

@[simp] theorem blockWords_nil : blockWords ([] : List (CollisionBlock α k)) = [] := rfl

@[simp] theorem blockWords_cons (B : CollisionBlock α k) (Bs : List (CollisionBlock α k)) :
    blockWords (B :: Bs) = B.word ++ blockWords Bs := rfl

/-- Sequentially request exactly these first-collision blocks from one oracle
stream, restarting immediately after the final observation of each block. -/
def sequentialBlocks (ω : ℕ → α) : List (CollisionBlock α k) → Prop
  | [] => True
  | B :: Bs => ω ∈ prefixEvent B.word ∧
      sequentialBlocks (shiftStream ω B.word.length) Bs

theorem sequentialBlocks_iff_prefix (ω : ℕ → α) (Bs : List (CollisionBlock α k)) :
    sequentialBlocks ω Bs ↔ ω ∈ prefixEvent (blockWords Bs) := by
  induction Bs generalizing ω with
  | nil => simp [sequentialBlocks, prefixEvent]
  | cons B Bs ih =>
    simp only [sequentialBlocks, blockWords_cons, mem_prefixEvent_append, ih]

theorem blockWords_weight (p : PMF α) (Bs : List (CollisionBlock α k)) :
    wordWeight p (blockWords Bs) = wordWeight (blockMass p) Bs := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih =>
    rw [blockWords_cons, wordWeight_append, ih, wordWeight_cons]
    rfl

open MeasureTheory
open scoped ENNReal

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem iidStream_sequentialBlocks (p : PMF α) (Bs : List (CollisionBlock α k)) :
    iidStream p {ω | sequentialBlocks ω Bs} = wordWeight (blockMass p) Bs := by
  have heq : {ω | sequentialBlocks ω Bs} = prefixEvent (blockWords Bs) := by
    ext ω
    exact sequentialBlocks_iff_prefix ω Bs
  rw [heq, iidStream_prefixEvent, blockWords_weight]

end ProbabilityPowering

import ProbabilityPowering.StreamWords
import ProbabilityPowering.IIDList

set_option autoImplicit false

/-!
# Independent collision blocks from a single IID oracle stream

For every finite number of requests, the events describing the actual successive
stopping blocks are disjoint, exhaustive almost surely, and have exactly the
product law. This includes all calls used to finish each block. No independence
between the length and map of one block is asserted or needed.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem sequentialBlocks_unique (ω : ℕ → α) (Bs Cs : List (CollisionBlock α k))
    (hlen : Bs.length = Cs.length) (hB : sequentialBlocks ω Bs)
    (hC : sequentialBlocks ω Cs) : Bs = Cs := by
  induction Bs generalizing ω Cs with
  | nil =>
    have hc : Cs = [] := List.length_eq_zero_iff.mp hlen.symm
    exact hc.symm
  | cons B Bs ih =>
    cases Cs with
    | nil => simp at hlen
    | cons C Cs =>
      obtain ⟨hb, hbs⟩ := hB
      obtain ⟨hc, hcs⟩ := hC
      have heq := B.eq_of_common_prefix C ω hb hc
      subst C
      have htail := ih (shiftStream ω B.word.length) Cs (by simpa using hlen) hbs hcs
      exact congrArg (List.cons B) htail

def requestedBlocksEvent (n : ℕ) (Bs : List (CollisionBlock α k)) : Set (ℕ → α) :=
  if Bs.length = n then {ω | sequentialBlocks ω Bs} else ∅

theorem mem_requestedBlocksEvent (ω : ℕ → α) (n : ℕ)
    (Bs : List (CollisionBlock α k)) :
    ω ∈ requestedBlocksEvent n Bs ↔ Bs.length = n ∧ sequentialBlocks ω Bs := by
  simp [requestedBlocksEvent]

theorem requestedBlocksEvents_disjoint (n : ℕ) :
    Pairwise (fun Bs Cs : List (CollisionBlock α k) =>
      Disjoint (requestedBlocksEvent n Bs) (requestedBlocksEvent n Cs)) := by
  intro Bs Cs hne
  apply Set.disjoint_left.mpr
  intro ω hB hC
  obtain ⟨hBl, hBs⟩ := (mem_requestedBlocksEvent ω n Bs).mp hB
  obtain ⟨hCl, hCs⟩ := (mem_requestedBlocksEvent ω n Cs).mp hC
  exact hne (sequentialBlocks_unique ω Bs Cs (hBl.trans hCl.symm) hBs hCs)

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] in
theorem measurableSet_requestedBlocksEvent (n : ℕ) (Bs : List (CollisionBlock α k)) :
    MeasurableSet (requestedBlocksEvent n Bs) := by
  unfold requestedBlocksEvent
  split_ifs
  · have heq : {ω | sequentialBlocks ω Bs} = prefixEvent (blockWords Bs) := by
      ext ω
      exact sequentialBlocks_iff_prefix ω Bs
    rw [heq]
    exact measurableSet_prefixEvent _
  · exact MeasurableSet.empty

theorem iidStream_requestedBlocksEvent (p : PMF α) (hk : 0 < k) (n : ℕ)
    (Bs : List (CollisionBlock α k)) :
    iidStream p (requestedBlocksEvent n Bs) = iidList (collisionBlockLaw p k hk) n Bs := by
  rw [iidList_apply]
  unfold requestedBlocksEvent
  split_ifs with h
  · rw [iidStream_sequentialBlocks]
    rfl
  · exact measure_empty

theorem iidStream_requestedBlocks_union (p : PMF α) (hk : 0 < k) (n : ℕ) :
    iidStream p (⋃ Bs : List (CollisionBlock α k), requestedBlocksEvent n Bs) = 1 := by
  rw [measure_iUnion (requestedBlocksEvents_disjoint n)
    (fun Bs => measurableSet_requestedBlocksEvent n Bs)]
  simp only [iidStream_requestedBlocksEvent p hk n]
  exact PMF.tsum_coe _

/-- Every finite number of requests finishes, simultaneously outside one null
set for the fixed source law. Together with the point-probability theorem above,
this is the complete finite-dimensional IID law of successive collision blocks. -/
theorem iidStream_ae_all_block_requests (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, ∀ n, ∃ Bs : List (CollisionBlock α k),
      Bs.length = n ∧ sequentialBlocks ω Bs := by
  apply ae_all_iff.mpr
  intro n
  have hm := MeasurableSet.iUnion (fun Bs : List (CollisionBlock α k) =>
    measurableSet_requestedBlocksEvent n Bs)
  have hae := (mem_ae_iff_prob_eq_one hm).mpr (iidStream_requestedBlocks_union p hk n)
  filter_upwards [hae] with ω hω
  obtain ⟨Bs, hBs⟩ := Set.mem_iUnion.mp hω
  exact ⟨Bs, (mem_requestedBlocksEvent ω n Bs).mp hBs⟩

end Probability
end ProbabilityPowering

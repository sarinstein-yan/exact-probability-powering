import ProbabilityPowering.StreamLaw
import ProbabilityPowering.CFTPAlgorithm
import ProbabilityPowering.BlockRestart

set_option autoImplicit false

/-!
# End-to-end execution on a single IID sample oracle

The decoder reads the first legal collision block and restarts immediately
after its last observation. Its definitions contain neither the source law
nor the target law. Defaults on nonterminating streams only totalize the
mathematical functions; the probability proofs exclude those streams.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

def blockExists (k : ℕ) (ω : ℕ → α) : Prop :=
  ∃ B : CollisionBlock α k, ω ∈ prefixEvent B.word

def readCollisionBlock (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : CollisionBlock α k :=
  if h : blockExists k ω then h.choose else CollisionBlock.constant (ω 0) k hk

theorem readCollisionBlock_of_prefix (hk : 0 < k) (ω : ℕ → α)
    (B : CollisionBlock α k) (hB : ω ∈ prefixEvent B.word) : readCollisionBlock k hk ω = B := by
  have h : blockExists k ω := ⟨B, hB⟩
  rw [readCollisionBlock, dif_pos h]
  exact CollisionBlock.eq_of_common_prefix h.choose B ω h.choose_spec hB

theorem readCollisionBlock_mem_prefix (hk : 0 < k) (ω : ℕ → α)
    (h : blockExists k ω) : ω ∈ prefixEvent (readCollisionBlock k hk ω).word := by
  rw [readCollisionBlock, dif_pos h]
  exact h.choose_spec

theorem readCollisionBlock_preimage (hk : 0 < k) (B : CollisionBlock α k) :
    readCollisionBlock k hk ⁻¹' {B} = prefixEvent B.word ∪
      ({ω | ¬blockExists k ω} ∩ {ω | CollisionBlock.constant (ω 0) k hk = B}) := by
  ext ω
  by_cases h : blockExists k ω
  · have hiff : readCollisionBlock k hk ω = B ↔ ω ∈ prefixEvent B.word := by
      constructor
      · intro hb
        simpa only [hb] using readCollisionBlock_mem_prefix hk ω h
      · exact readCollisionBlock_of_prefix hk ω B
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_inter_iff, Set.mem_setOf_eq, h, not_true_eq_false, false_and, or_false] using hiff
  · have hnot : ω ∉ prefixEvent B.word := fun hB => h ⟨B, hB⟩
    simp [readCollisionBlock, h, hnot]

def afterCollisionBlock (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : ℕ → α :=
  shiftStream ω (readCollisionBlock k hk ω).word.length

def decodedBlocks (k : ℕ) (hk : 0 < k) : (ℕ → α) → ℕ → CollisionBlock α k
  | ω, 0 => readCollisionBlock k hk ω
  | ω, n + 1 => decodedBlocks k hk (afterCollisionBlock k hk ω) n

theorem decodedBlocks_samples_succ (hk : 0 < k) (ω : ℕ → α) (n : ℕ) :
    samples (decodedBlocks k hk ω) (n + 1) = readCollisionBlock k hk ω ::
      samples (decodedBlocks k hk (afterCollisionBlock k hk ω)) n := by
  exact List.ofFn_succ

theorem decodedBlocks_samples_of_sequential (hk : 0 < k) (ω : ℕ → α)
    (Bs : List (CollisionBlock α k)) (hBs : sequentialBlocks ω Bs) :
    samples (decodedBlocks k hk ω) Bs.length = Bs := by
  induction Bs generalizing ω with
  | nil => rfl
  | cons B Bs ih =>
    obtain ⟨hB, hBs⟩ := hBs
    have hf := readCollisionBlock_of_prefix hk ω B hB
    have ha : afterCollisionBlock k hk ω = shiftStream ω B.word.length := by
      rw [afterCollisionBlock, hf]
    rw [List.length_cons, decodedBlocks_samples_succ, hf, ha, ih _ hBs]

def oracleOutput (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : α :=
  cftpOutput (decodedBlocks k hk ω)

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurableSet_blockExists (k : ℕ) : MeasurableSet {ω : ℕ → α | blockExists k ω} := by
  have heq : {ω : ℕ → α | blockExists k ω} =
      ⋃ B : CollisionBlock α k, prefixEvent B.word := by
    ext ω
    simp [blockExists]
  rw [heq]
  exact MeasurableSet.iUnion (fun B => measurableSet_prefixEvent B.word)

theorem measurable_readCollisionBlock (hk : 0 < k) : Measurable (readCollisionBlock (α := α) k hk) := by
  apply measurable_to_countable'
  intro B
  rw [readCollisionBlock_preimage]
  apply (measurableSet_prefixEvent B.word).union
  apply (measurableSet_blockExists k).compl.inter
  exact (measurableSet_singleton B).preimage
    ((measurable_of_countable (fun a => CollisionBlock.constant a k hk)).comp
      (measurable_pi_apply 0))

theorem measurable_afterCollisionBlock (hk : 0 < k) : Measurable (afterCollisionBlock (α := α) k hk) := by
  apply measurable_pi_iff.mpr
  intro i
  have hev : Measurable (fun u : (ℕ → α) × ℕ => u.1 u.2) :=
    measurable_from_prod_countable_left (fun j => measurable_pi_apply j)
  have hi : Measurable (fun ω : ℕ → α => (readCollisionBlock k hk ω).word.length + i) :=
    (measurable_of_countable (fun B : CollisionBlock α k => B.word.length + i)).comp
      (measurable_readCollisionBlock hk)
  exact hev.comp (measurable_id.prodMk hi)

theorem measurable_decodedBlocks (hk : 0 < k) : Measurable (decodedBlocks (α := α) k hk) := by
  apply measurable_pi_iff.mpr
  intro n
  induction n with
  | zero => exact measurable_readCollisionBlock hk
  | succ n ih => exact ih.comp (measurable_afterCollisionBlock hk)

local instance : MeasurableSpace (List (CollisionBlock α k)) := ⊤

theorem decodedBlocks_samples_law (p : PMF α) (hk : 0 < k) (n : ℕ) :
    (iidStream p).map (fun ω => samples (decodedBlocks k hk ω) n) =
      (iidList (collisionBlockLaw p k hk) n).toMeasure := by
  apply Measure.ext_of_singleton
  intro Bs
  have hm : Measurable (fun ω : ℕ → α => samples (decodedBlocks k hk ω) n) :=
    (measurable_samples_top n).comp (measurable_decodedBlocks hk)
  rw [Measure.map_apply hm
    (measurableSet_singleton Bs),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton Bs)]
  calc
    iidStream p ((fun ω => samples (decodedBlocks k hk ω) n) ⁻¹' {Bs}) =
        iidStream p (requestedBlocksEvent n Bs) := by
      apply measure_congr
      filter_upwards [iidStream_ae_all_block_requests p hk] with ω hω
      obtain ⟨Cs, hCl, hCs⟩ := hω n
      have hd : samples (decodedBlocks k hk ω) n = Cs := by
        simpa only [hCl] using decodedBlocks_samples_of_sequential hk ω Cs hCs
      apply propext
      change samples (decodedBlocks k hk ω) n = Bs ↔ ω ∈ requestedBlocksEvent n Bs
      rw [mem_requestedBlocksEvent]
      constructor
      · intro hB
        have heq : Cs = Bs := hd.symm.trans hB
        rw [← heq]
        exact ⟨hCl, hCs⟩
      · rintro ⟨hBl, hBs⟩
        simpa only [hBl] using decodedBlocks_samples_of_sequential hk ω Bs hBs
    _ = iidList (collisionBlockLaw p k hk) n Bs := iidStream_requestedBlocksEvent p hk n Bs

theorem decodedBlocks_law (p : PMF α) (hk : 0 < k) :
    (iidStream p).map (decodedBlocks k hk) = iidStream (collisionBlockLaw p k hk) := by
  apply eq_iidStream_of_samples_law
  intro n
  rw [Measure.map_map (measurable_samples_top n) (measurable_decodedBlocks hk)]
  exact decodedBlocks_samples_law p hk n

theorem measurable_oracleOutput (hk : 0 < k) : Measurable (oracleOutput (α := α) k hk) :=
  measurable_cftpOutput.comp (measurable_decodedBlocks hk)

theorem oracleOutput_law (p : PMF α) (hk : 0 < k) :
    (iidStream p).map (oracleOutput k hk) = (powered p k hk).toMeasure := by
  change (iidStream p).map (cftpOutput ∘ decodedBlocks k hk) = _
  rw [← Measure.map_map measurable_cftpOutput (measurable_decodedBlocks hk),
    decodedBlocks_law, cftpOutput_law]

theorem iidStream_ae_oracleTerminates (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, cftpTerminates (decodedBlocks k hk ω) := by
  have hae : ∀ᵐ σ ∂(iidStream p).map (decodedBlocks k hk), cftpTerminates σ := by
    rw [decodedBlocks_law]
    exact iidBlocks_ae_cftpTerminates p hk
  exact ae_of_ae_map (measurable_decodedBlocks hk).aemeasurable hae

/-- The source oracle actually supplies a finite list of completed blocks whose
backward composition equals the reported output everywhere. This excludes
termination based on a decoder default on a nonterminating block. -/
theorem iidStream_ae_oracle_finished (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, ∃ Bs : List (CollisionBlock α k), Bs ≠ [] ∧
      sequentialBlocks ω Bs ∧ ∀ x,
        CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = oracleOutput k hk ω := by
  filter_upwards [iidStream_ae_oracleTerminates p hk,
    iidStream_ae_all_block_requests p hk] with ω ht hblocks
  let σ := decodedBlocks k hk ω
  let n := Nat.find ht
  let Bs := samples σ (n + 1)
  have hn : (cftpTable σ n).keys = ∅ := Nat.find_spec ht
  refine ⟨Bs, ?_, ?_, ?_⟩
  · intro hb
    have hl := congrArg List.length hb
    simp [Bs] at hl
  · obtain ⟨Cs, hCl, hCs⟩ := hblocks (n + 1)
    have heq : Bs = Cs := by
      simpa only [hCl] using decodedBlocks_samples_of_sequential hk ω Cs hCs
    exact heq.symm ▸ hCs
  · have hd : (cftpTable σ n).default = cftpOutput σ := by
      simp [cftpOutput, ht, n, σ]
    exact (coalescenceEvent_iff_table σ n _).mpr ⟨hn, hd⟩

theorem oracleOutput_probability (p : PMF α) (hk : 0 < k) (y : α) :
    iidStream p {ω | oracleOutput k hk ω = y} = p y ^ k / powerSum p k := by
  change iidStream p (oracleOutput k hk ⁻¹' {y}) = _
  rw [← Measure.map_apply (measurable_oracleOutput hk) (measurableSet_singleton y),
    oracleOutput_law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  exact powered_apply p k hk y

end Probability
end ProbabilityPowering

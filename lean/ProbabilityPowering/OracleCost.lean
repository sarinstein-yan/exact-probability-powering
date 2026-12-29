import ProbabilityPowering.BlockCost

set_option autoImplicit false

/-!
# Actual oracle call count and Wald's identity

The raw call count is the first finite observation prefix that contains a
nonempty sequence of completed collision blocks with constant composition.
It is infinity when no such prefix exists. In particular, the totalized block
decoder cannot manufacture a finite call count on a nonterminating source path.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

def oracleCompletedAt (k : ℕ) (ω : ℕ → α) (n : ℕ) : Prop :=
  ∃ Bs : List (CollisionBlock α k), Bs ≠ [] ∧ (blockWords Bs).length = n ∧
    sequentialBlocks ω Bs ∧ ∃ y, ∀ x,
      CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y

def oracleCallTime (k : ℕ) (ω : ℕ → α) : WithTop ℕ :=
  if h : ∃ n, oracleCompletedAt k ω n then (Nat.find h : ℕ) else ⊤

theorem oracleCallTime_le_iff (k : ℕ) (ω : ℕ → α) (n : ℕ) :
    oracleCallTime k ω ≤ n ↔ ∃ d, d ≤ n ∧ oracleCompletedAt k ω d := by
  unfold oracleCallTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      exact ⟨Nat.find h, hn, Nat.find_spec h⟩
    · rintro ⟨d, hdn, hd⟩
      exact (Nat.find_min' h hd).trans hdn
  · have hn : ¬ ∃ d, d ≤ n ∧ oracleCompletedAt k ω d :=
      fun ⟨d, _, hd⟩ => h ⟨d, hd⟩
    simp [hn]

theorem oracleCallTime_le_iff_blocks (k : ℕ) (ω : ℕ → α) (n : ℕ) :
    oracleCallTime k ω ≤ n ↔ ∃ Bs : List (CollisionBlock α k), Bs ≠ [] ∧
      (blockWords Bs).length ≤ n ∧ sequentialBlocks ω Bs ∧
      ∃ y, ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y := by
  rw [oracleCallTime_le_iff]
  constructor
  · rintro ⟨d, hdn, Bs, hne, hlen, hBs, hc⟩
    exact ⟨Bs, hne, hlen ▸ hdn, hBs, hc⟩
  · rintro ⟨Bs, hne, hlen, hBs, hc⟩
    exact ⟨_, hlen, Bs, hne, rfl, hBs, hc⟩

theorem oracleCallTime_of_completed_decoding (hk : 0 < k) (ω : ℕ → α) (n : ℕ)
    (ht : cftpTime (decodedBlocks k hk ω) = n)
    (hactual : sequentialBlocks ω (samples (decodedBlocks k hk ω) n)) :
    oracleCallTime k ω = blockPrefixCalls (decodedBlocks k hk ω) n := by
  let σ := decodedBlocks k hk ω
  have hn : 0 < n := by
    have hp := cftpTime_pos σ
    rw [ht] at hp
    exact_mod_cast hp
  have hne : samples σ n ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [samples_length, List.length_nil] at hl
    omega
  have hdone : oracleCompletedAt k ω (blockPrefixCalls σ n) :=
    ⟨samples σ n, hne, rfl, hactual, constant_of_cftpTime_le σ n (le_of_eq ht)⟩
  have hminimal : ∀ d, oracleCompletedAt k ω d → blockPrefixCalls σ n ≤ d := by
    rintro d ⟨Bs, hBs, hlen, hseq, hc⟩
    have hdec := decodedBlocks_samples_of_sequential hk ω Bs hseq
    have hpos : 0 < Bs.length := by
      cases Bs with
      | nil => exact False.elim (hBs rfl)
      | cons B Bs => simp
    have hco : ∃ y, ∀ x, CollisionMap.backward
        ((samples σ Bs.length).map CollisionBlock.toCollisionMap) x = y := by
      rw [hdec]
      exact hc
    have htime := cftpTime_le_of_constant σ Bs.length hpos hco
    have hnl : n ≤ Bs.length := by
      rw [ht] at htime
      exact_mod_cast htime
    calc
      blockPrefixCalls σ n ≤ blockPrefixCalls σ Bs.length := blockPrefixCalls_mono σ hnl
      _ = (blockWords Bs).length := congrArg (fun Cs => (blockWords Cs).length) hdec
      _ = d := hlen
  have hex : ∃ d, oracleCompletedAt k ω d := ⟨_, hdone⟩
  have hfind : Nat.find hex = blockPrefixCalls σ n :=
    Nat.le_antisymm (Nat.find_min' hex hdone) (hminimal _ (Nat.find_spec hex))
  rw [oracleCallTime, dif_pos hex, hfind]

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem oracleCallTime_isStoppingTime (k : ℕ) :
    IsStoppingTime (sampleFiltration (α := α)) (oracleCallTime k) := by
  intro n
  let S : Set (List α) := {xs | ∃ Bs : List (CollisionBlock α k), Bs ≠ [] ∧
    (blockWords Bs).length ≤ n ∧ xs.take (blockWords Bs).length = blockWords Bs ∧
    ∃ y, ∀ x, CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) x = y}
  have heq : {ω : ℕ → α | oracleCallTime k ω ≤ n} =
      (fun ω => samples ω n) ⁻¹' S := by
    ext ω
    rw [Set.mem_setOf_eq, oracleCallTime_le_iff_blocks]
    constructor
    · rintro ⟨Bs, hne, hlen, hBs, hc⟩
      refine ⟨Bs, hne, hlen, ?_, hc⟩
      rw [samples_take ω hlen]
      exact (mem_prefixEvent_iff ω _).mp ((sequentialBlocks_iff_prefix ω Bs).mp hBs)
    · rintro ⟨Bs, hne, hlen, hword, hc⟩
      refine ⟨Bs, hne, hlen, ?_, hc⟩
      rw [samples_take ω hlen] at hword
      exact (sequentialBlocks_iff_prefix ω Bs).mpr ((mem_prefixEvent_iff ω _).mpr hword)
  change MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → α => samples ω n) ⊤]
    {ω | oracleCallTime k ω ≤ n}
  rw [heq]
  exact ⟨S, trivial, rfl⟩

theorem iidStream_ae_oracleCallTime_eq (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, ENat.toENNReal (oracleCallTime k ω) =
      stoppedBlockCalls (decodedBlocks k hk ω) := by
  filter_upwards [iidStream_ae_oracleTerminates p hk,
    iidStream_ae_all_block_requests p hk] with ω ht hblocks
  let σ := decodedBlocks k hk ω
  let n := Nat.find ht + 1
  have htime : cftpTime σ = n := by simp [cftpTime, ht, n, σ]
  obtain ⟨Bs, hlen, hseq⟩ := hblocks n
  have hdec : samples σ n = Bs := by
    simpa only [hlen] using decodedBlocks_samples_of_sequential hk ω Bs hseq
  have hactual : sequentialBlocks ω (samples σ n) := hdec.symm ▸ hseq
  rw [oracleCallTime_of_completed_decoding hk ω n htime hactual,
    stoppedBlockCalls_of_time σ n htime]
  rfl

theorem iidStream_ae_oracleCallTime_finite (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, oracleCallTime k ω ≠ ⊤ := by
  filter_upwards [iidStream_ae_oracleTerminates p hk,
    iidStream_ae_all_block_requests p hk] with ω ht hblocks
  let σ := decodedBlocks k hk ω
  let n := Nat.find ht + 1
  have htime : cftpTime σ = n := by simp [cftpTime, ht, n, σ]
  obtain ⟨Bs, hlen, hseq⟩ := hblocks n
  have hdec : samples σ n = Bs := by
    simpa only [hlen] using decodedBlocks_samples_of_sequential hk ω Bs hseq
  rw [oracleCallTime_of_completed_decoding hk ω n htime (hdec.symm ▸ hseq)]
  simp

theorem oracleCost_wald (p : PMF α) (hk : 0 < k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) =
      meanBlockLength p k hk * meanMapCount p k hk := by
  calc
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) =
        ∫⁻ ω, stoppedBlockCalls (decodedBlocks k hk ω) ∂iidStream p :=
      lintegral_congr_ae (iidStream_ae_oracleCallTime_eq p hk)
    _ = ∫⁻ σ, stoppedBlockCalls σ ∂(iidStream p).map (decodedBlocks k hk) :=
      (lintegral_map measurable_stoppedBlockCalls (measurable_decodedBlocks hk)).symm
    _ = meanBlockLength p k hk * meanMapCount p k hk := by
      rw [decodedBlocks_law, blockCost_wald]

/-- All three expectations refer to the original oracle probability space. -/
theorem oracleCost_wald_raw (p : PMF α) (hk : 0 < k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) =
      (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) *
        ∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω)) ∂iidStream p := by
  rw [oracleCost_wald, meanBlockLength_eq_collisionTime, meanMapCount_eq_decodedTime]

end Probability
end ProbabilityPowering

import ProbabilityPowering.PredictableCost
import ProbabilityPowering.OracleExecution
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false

/-! # Inclusive block lengths and expected stopped block cost -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Classical ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem blockWords_append (Bs Cs : List (CollisionBlock α k)) :
    blockWords (Bs ++ Cs) = blockWords Bs ++ blockWords Cs := by
  simp [blockWords, List.map_append, List.flatten_append]

def blockPrefixCalls (σ : ℕ → CollisionBlock α k) (n : ℕ) : ℕ :=
  (blockWords (samples σ n)).length

@[simp] theorem blockPrefixCalls_zero (σ : ℕ → CollisionBlock α k) : blockPrefixCalls σ 0 = 0 := rfl

theorem blockPrefixCalls_succ (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockPrefixCalls σ (n + 1) = blockPrefixCalls σ n + (σ n).word.length := by
  simp [blockPrefixCalls, samples_succ, blockWords_append]

theorem blockPrefixCalls_mono (σ : ℕ → CollisionBlock α k) : Monotone (blockPrefixCalls σ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [blockPrefixCalls_succ]
  exact Nat.le_add_right _ _

theorem blockPrefixCalls_eq_sum (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockPrefixCalls σ n = ∑ r ∈ Finset.range n, (σ r).word.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [blockPrefixCalls_succ, Finset.sum_range_succ, ih]

def stoppedBlockCalls (σ : ℕ → CollisionBlock α k) : ℝ≥0∞ :=
  stoppedCost (fun B => (B.word.length : ℝ≥0∞)) cftpTime σ

theorem stoppedBlockCalls_of_time (σ : ℕ → CollisionBlock α k) (n : ℕ)
    (ht : cftpTime σ = n) : stoppedBlockCalls σ = blockPrefixCalls σ n := by
  rw [stoppedBlockCalls, stoppedCost_of_eq _ _ σ n ht, blockPrefixCalls_eq_sum]
  simp only [Nat.cast_sum]

theorem cftpTime_le_of_constant (σ : ℕ → CollisionBlock α k) (n : ℕ) (hn : 0 < n)
    (hc : ∃ y, ∀ x, CollisionMap.backward
      ((samples σ n).map CollisionBlock.toCollisionMap) x = y) : cftpTime σ ≤ n := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨y, hy⟩ := hc
    apply (cftpTime_le_succ_iff σ n).mpr
    exact ((coalescenceEvent_iff_table σ n y).mp hy).1

theorem constant_of_cftpTime_le (σ : ℕ → CollisionBlock α k) (n : ℕ)
    (ht : cftpTime σ ≤ n) : ∃ y, ∀ x, CollisionMap.backward
      ((samples σ n).map CollisionBlock.toCollisionMap) x = y := by
  cases n with
  | zero => exact False.elim ((not_le.mpr (cftpTime_pos σ)) (by simpa using ht))
  | succ n =>
    have he := (cftpTime_le_succ_iff σ n).mp ht
    exact ⟨(cftpTable σ n).default,
      (coalescenceEvent_iff_table σ n _).mpr ⟨he, rfl⟩⟩

section Probability

variable [Countable α]

def meanBlockLength (p : PMF α) (k : ℕ) (hk : 0 < k) : ℝ≥0∞ :=
  ∫⁻ B, (B.word.length : ℝ≥0∞) ∂(collisionBlockLaw p k hk).toMeasure

def meanMapCount (p : PMF α) (k : ℕ) (hk : 0 < k) : ℝ≥0∞ :=
  ∫⁻ σ, ENat.toENNReal (cftpTime σ) ∂iidStream (collisionBlockLaw p k hk)

theorem meanBlockLength_eq_tsum (p : PMF α) (hk : 0 < k) :
    meanBlockLength p k hk = ∑' B : CollisionBlock α k, blockMass p B * B.word.length := by
  rw [meanBlockLength, lintegral_countable']
  apply tsum_congr
  intro B
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton B), collisionBlockLaw_apply]
  exact mul_comm _ _

theorem measurable_stoppedBlockCalls : Measurable (stoppedBlockCalls (α := α) (k := k)) :=
  measurable_stoppedCost _ cftpTime_isStoppingTime

theorem blockCost_wald (p : PMF α) (hk : 0 < k) :
    (∫⁻ σ, stoppedBlockCalls σ ∂iidStream (collisionBlockLaw p k hk)) =
      meanBlockLength p k hk * meanMapCount p k hk :=
  iidStream_lintegral_stoppedCost (collisionBlockLaw p k hk)
    (fun B => B.word.length) cftpTime_isStoppingTime

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem readCollisionBlock_law (p : PMF α) (hk : 0 < k) :
    (iidStream p).map (readCollisionBlock k hk) = (collisionBlockLaw p k hk).toMeasure := by
  calc
    (iidStream p).map (readCollisionBlock k hk) =
        ((iidStream p).map (decodedBlocks k hk)).map (fun σ => σ 0) := by
      rw [Measure.map_map (measurable_pi_apply 0) (measurable_decodedBlocks hk)]
      rfl
    _ = (iidStream (collisionBlockLaw p k hk)).map (fun σ => σ 0) := by rw [decodedBlocks_law]
    _ = _ := by rw [iidStream, Measure.infinitePi_map_eval]

theorem meanBlockLength_eq_collisionTime (p : PMF α) (hk : 0 < k) :
    meanBlockLength p k hk = ∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p := by
  rw [meanBlockLength, ← readCollisionBlock_law p hk,
    lintegral_map (measurable_of_countable (fun B : CollisionBlock α k =>
      (B.word.length : ℝ≥0∞))) (measurable_readCollisionBlock hk)]
  apply lintegral_congr_ae
  filter_upwards [iidStream_ae_collisionBlock p hk] with ω hω
  have hp := readCollisionBlock_mem_prefix hk ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock k hk ω) ω hp
  rw [ht]
  rfl

theorem meanMapCount_eq_decodedTime (p : PMF α) (hk : 0 < k) :
    meanMapCount p k hk =
      ∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω)) ∂iidStream p := by
  rw [meanMapCount, ← decodedBlocks_law p hk,
    lintegral_map (measurable_stoppingTimeENNReal cftpTime_isStoppingTime)
      (measurable_decodedBlocks hk)]

end Probability
end ProbabilityPowering

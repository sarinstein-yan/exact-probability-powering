import ProbabilityPowering.UniformCost

set_option autoImplicit false

/-!
# Dictionary operations and live entries of the sample-only implementation

Charges count lookups, writes, key visits and per-entry disposal. Count-map
construction uses three operations per draw, visits and copies its keys, disposes its entries,
and removes the winner from the returned exemption set. Composition visits
all fresh exemptions, looks them up, inserts the actual new exceptions, and
disposes the old dictionary and the fresh exemption set.

Live entries include the old exception dictionary, the count dictionary while
the exemption set is formed, and both exception dictionaries during an update.
The oracle's input stream and the mathematical probability space are not stored.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem ExceptionMap.extend_append (D : ExceptionMap α) (Fs Gs : List (CollisionMap α)) :
    D.extend (Fs ++ Gs) = (D.extend Fs).extend Gs := by
  induction Fs generalizing D with
  | nil => rfl
  | cons F Fs ih => exact ih (D.update F)

theorem cftpTable_zero (σ : ℕ → CollisionBlock α k) :
    cftpTable σ 0 = ExceptionMap.ofCollision (σ 0).toCollisionMap := rfl

theorem cftpTable_succ (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    cftpTable σ (n + 1) = (cftpTable σ n).update (σ (n + 1)).toCollisionMap := by
  simp only [cftpTable, samples_succ, List.map_append, List.map_singleton,
    ExceptionMap.extend_append, ExceptionMap.extend, shiftStream, Nat.add_comm 1 n]

theorem CollisionBlock.exempt_subset_seen (B : CollisionBlock α k) :
    B.toCollisionMap.exempt ⊆ B.word.toFinset := by
  intro a ha
  exact List.mem_toFinset.mpr (List.mem_append_left _ ((B.mem_exempt a).mp ha).2)

theorem CollisionBlock.exempt_card_le_length (B : CollisionBlock α k) :
    B.toCollisionMap.exempt.card ≤ B.word.length :=
  (Finset.card_le_card B.exempt_subset_seen).trans B.word.toFinset_card_le

theorem cftpTable_keys_subset_exempt (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (cftpTable σ n).keys ⊆ (σ n).toCollisionMap.exempt := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => rw [cftpTable_succ]; exact ExceptionMap.update_keys_subset _ _

theorem cftpTable_keys_card_le_length (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    (cftpTable σ n).keys.card ≤ (σ n).word.length :=
  (Finset.card_le_card (cftpTable_keys_subset_exempt σ n)).trans (σ n).exempt_card_le_length

def oldExceptionEntries (σ : ℕ → CollisionBlock α k) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (cftpTable σ n).keys.card

def blockDictionaryOps (σ : ℕ → CollisionBlock α k) (n : ℕ) : ℕ :=
  3 * (σ n).word.length + 3 * (σ n).word.toFinset.card + 1 +
    if n = 0 then 3 * (σ n).toCollisionMap.exempt.card
    else 1 + 3 * (σ n).toCollisionMap.exempt.card + (cftpTable σ n).keys.card + oldExceptionEntries σ n

def blockPeakEntries (σ : ℕ → CollisionBlock α k) (n : ℕ) : ℕ :=
  oldExceptionEntries σ n +
    max ((σ n).word.toFinset.card + (σ n).toCollisionMap.exempt.card)
      ((σ n).toCollisionMap.exempt.card + (cftpTable σ n).keys.card)

theorem blockDictionaryOps_le (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockDictionaryOps σ n ≤ 12 * (σ n).word.length + oldExceptionEntries σ n := by
  have hs := (σ n).word.toFinset_card_le
  have ha := (σ n).exempt_card_le_length
  have hd := cftpTable_keys_card_le_length σ n
  have hp : 0 < (σ n).word.length := by rw [CollisionBlock.word_length]; omega
  unfold blockDictionaryOps
  split_ifs <;> omega

theorem blockPeakEntries_le (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockPeakEntries σ n ≤ oldExceptionEntries σ n + 2 * (σ n).word.length := by
  have hs := (σ n).word.toFinset_card_le
  have ha := (σ n).exempt_card_le_length
  have hd := cftpTable_keys_card_le_length σ n
  apply Nat.add_le_add_left
  exact max_le (by omega) (by omega)

def partialExceptionKeys (D : ExceptionMap α) (F : CollisionMap α) (U : Finset α) : Finset α :=
  U.filter (fun x => D.eval x ≠ D.eval F.winner)

theorem partialExceptionKeys_subset (D : ExceptionMap α) (F : CollisionMap α) (U : Finset α)
    (hU : U ⊆ F.exempt) : partialExceptionKeys D F U ⊆ (D.update F).keys := by
  intro x hx
  obtain ⟨hxU, hxval⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hU hxU, hxval⟩

theorem block_count_phase_entries_le (σ : ℕ → CollisionBlock α k) (n r : ℕ)
    (U : Finset α) (hU : U ⊆ (σ n).toCollisionMap.exempt) :
    oldExceptionEntries σ n + ((σ n).word.take r).toFinset.card + U.card ≤ blockPeakEntries σ n := by
  have hc : ((σ n).word.take r).toFinset ⊆ (σ n).word.toFinset :=
    fun _ ha => List.mem_toFinset.mpr ((List.take_subset _ _) (List.mem_toFinset.mp ha))
  have hc' := Finset.card_le_card hc
  have hu := Finset.card_le_card hU
  have hm := le_max_left
    ((σ n).word.toFinset.card + (σ n).toCollisionMap.exempt.card)
    ((σ n).toCollisionMap.exempt.card + (cftpTable σ n).keys.card)
  unfold blockPeakEntries
  omega

theorem block_update_phase_entries_le (σ : ℕ → CollisionBlock α k) (n : ℕ)
    (U : Finset α) (hU : U ⊆ (σ (n + 1)).toCollisionMap.exempt) :
    (cftpTable σ n).keys.card + (σ (n + 1)).toCollisionMap.exempt.card +
      (partialExceptionKeys (cftpTable σ n) (σ (n + 1)).toCollisionMap U).card ≤
        blockPeakEntries σ (n + 1) := by
  have hc := Finset.card_le_card (partialExceptionKeys_subset (cftpTable σ n) _ U hU)
  rw [← cftpTable_succ] at hc
  have hm := le_max_right
    ((σ (n + 1)).word.toFinset.card + (σ (n + 1)).toCollisionMap.exempt.card)
    ((σ (n + 1)).toCollisionMap.exempt.card + (cftpTable σ (n + 1)).keys.card)
  simp only [blockPeakEntries, oldExceptionEntries]
  omega

theorem block_initialization_entries_le (σ : ℕ → CollisionBlock α k)
    (U : Finset α) (hU : U ⊆ (σ 0).toCollisionMap.exempt) :
    (σ 0).toCollisionMap.exempt.card + U.card ≤ blockPeakEntries σ 0 := by
  have hu := Finset.card_le_card hU
  have hm := le_max_right
    ((σ 0).word.toFinset.card + (σ 0).toCollisionMap.exempt.card)
    ((σ 0).toCollisionMap.exempt.card + (cftpTable σ 0).keys.card)
  simpa only [blockPeakEntries, oldExceptionEntries, zero_add] using
    (Nat.add_le_add_left hu (σ 0).toCollisionMap.exempt.card).trans hm

def dictionaryOps (σ : ℕ → CollisionBlock α k) : ℝ≥0∞ :=
  ∑' n, (blockDictionaryOps σ n : ℝ≥0∞) * requestIndicator cftpTime n σ

def peakDictionaryEntries (σ : ℕ → CollisionBlock α k) : ℝ≥0∞ :=
  ⨆ n, (blockPeakEntries σ n : ℝ≥0∞) * requestIndicator cftpTime n σ

theorem requestIndicator_antitone {β : Type*} (τ : (ℕ → β) → WithTop ℕ) (σ : ℕ → β)
    {m n : ℕ} (hmn : m ≤ n) : requestIndicator τ n σ ≤ requestIndicator τ m σ := by
  by_cases hn : (n : WithTop ℕ) < τ σ
  · have hm : (m : WithTop ℕ) < τ σ := lt_of_le_of_lt (by exact_mod_cast hmn) hn
    simp [requestIndicator, hm, hn]
  · simp [requestIndicator, hn]

theorem oldExceptionEntries_stopped_le (σ : ℕ → CollisionBlock α k) :
    (∑' n, (oldExceptionEntries σ n : ℝ≥0∞) * requestIndicator cftpTime n σ) ≤ stoppedBlockCalls σ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [oldExceptionEntries, Nat.cast_zero, zero_mul, zero_add]
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul'
  · change ((cftpTable σ n).keys.card : ℝ≥0∞) ≤ ((σ n).word.length : ℝ≥0∞)
    exact_mod_cast cftpTable_keys_card_le_length σ n
  · exact requestIndicator_antitone cftpTime σ (Nat.le_succ n)

theorem dictionaryOps_le_stoppedBlockCalls (σ : ℕ → CollisionBlock α k) :
    dictionaryOps σ ≤ 13 * stoppedBlockCalls σ := by
  calc
    dictionaryOps σ ≤ ∑' n, (12 * ((σ n).word.length : ℝ≥0∞) * requestIndicator cftpTime n σ +
        (oldExceptionEntries σ n : ℝ≥0∞) * requestIndicator cftpTime n σ) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hc : (blockDictionaryOps σ n : ℝ≥0∞) ≤
          12 * ((σ n).word.length : ℝ≥0∞) + (oldExceptionEntries σ n : ℝ≥0∞) := by
        exact_mod_cast blockDictionaryOps_le σ n
      calc
        _ ≤ (12 * ((σ n).word.length : ℝ≥0∞) + (oldExceptionEntries σ n : ℝ≥0∞)) *
            requestIndicator cftpTime n σ := mul_le_mul' hc le_rfl
        _ = _ := by ring
    _ = 12 * stoppedBlockCalls σ +
        ∑' n, (oldExceptionEntries σ n : ℝ≥0∞) * requestIndicator cftpTime n σ := by
      rw [ENNReal.tsum_add]
      congr 1
      simp only [stoppedBlockCalls, stoppedCost, mul_assoc, ENNReal.tsum_mul_left]
    _ ≤ 12 * stoppedBlockCalls σ + stoppedBlockCalls σ :=
      add_le_add le_rfl (oldExceptionEntries_stopped_le σ)
    _ = _ := by ring

theorem peakDictionaryEntries_le_stoppedBlockCalls (σ : ℕ → CollisionBlock α k) :
    peakDictionaryEntries σ ≤ 3 * stoppedBlockCalls σ := by
  apply iSup_le
  intro n
  have ho : (oldExceptionEntries σ n : ℝ≥0∞) * requestIndicator cftpTime n σ ≤ stoppedBlockCalls σ :=
    (ENNReal.le_tsum n).trans (oldExceptionEntries_stopped_le σ)
  have hj : ((σ n).word.length : ℝ≥0∞) * requestIndicator cftpTime n σ ≤ stoppedBlockCalls σ :=
    ENNReal.le_tsum n
  have hb : (blockPeakEntries σ n : ℝ≥0∞) ≤
      (oldExceptionEntries σ n : ℝ≥0∞) + 2 * ((σ n).word.length : ℝ≥0∞) := by
    exact_mod_cast blockPeakEntries_le σ n
  calc
    _ ≤ ((oldExceptionEntries σ n : ℝ≥0∞) + 2 * ((σ n).word.length : ℝ≥0∞)) *
        requestIndicator cftpTime n σ := mul_le_mul' hb le_rfl
    _ = (oldExceptionEntries σ n : ℝ≥0∞) * requestIndicator cftpTime n σ +
        2 * (((σ n).word.length : ℝ≥0∞) * requestIndicator cftpTime n σ) := by ring
    _ ≤ stoppedBlockCalls σ + 2 * stoppedBlockCalls σ :=
      add_le_add ho (mul_le_mul' le_rfl hj)
    _ = _ := by ring

theorem one_le_stoppedBlockCalls (σ : ℕ → CollisionBlock α k) :
    1 ≤ stoppedBlockCalls σ := by
  have hj : 1 ≤ (σ 0).word.length := by rw [CollisionBlock.word_length]; omega
  calc
    (1 : ℝ≥0∞) ≤ ((σ 0).word.length : ℝ≥0∞) := by exact_mod_cast hj
    _ = ((σ 0).word.length : ℝ≥0∞) * requestIndicator cftpTime 0 σ := by
      simp [requestIndicator, cftpTime_pos σ]
    _ ≤ _ := ENNReal.le_tsum 0

/-- Two label slots per dictionary entry and six scalar/iteration label slots.
This also covers keys and values stored separately during the update. -/
def peakStoredLabels (σ : ℕ → CollisionBlock α k) : ℝ≥0∞ :=
  2 * peakDictionaryEntries σ + 6

theorem peakStoredLabels_le_stoppedBlockCalls (σ : ℕ → CollisionBlock α k) :
    peakStoredLabels σ ≤ 12 * stoppedBlockCalls σ := by
  have hc : (6 : ℝ≥0∞) ≤ 6 * stoppedBlockCalls σ := by
    simpa only [mul_one] using mul_le_mul' (le_rfl : (6 : ℝ≥0∞) ≤ 6)
      (one_le_stoppedBlockCalls σ)
  calc
    _ ≤ 2 * (3 * stoppedBlockCalls σ) + 6 * stoppedBlockCalls σ :=
      add_le_add (mul_le_mul' le_rfl (peakDictionaryEntries_le_stoppedBlockCalls σ)) hc
    _ = _ := by ring

end ProbabilityPowering

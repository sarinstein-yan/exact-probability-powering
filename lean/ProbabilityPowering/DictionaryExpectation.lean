import ProbabilityPowering.DictionaryWork

set_option autoImplicit false

/-! # Measurable bookkeeping costs and their original-oracle expectations -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α] {k : ℕ}

theorem measurable_cftpTable_keys_card (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => (cftpTable σ n).keys.card) := by
  letI : MeasurableSpace (List (CollisionBlock α k)) := ⊤
  let f : List (CollisionBlock α k) → ℕ := fun Bs => match Bs with
    | [] => 0
    | B :: Bs => ((ExceptionMap.ofCollision B.toCollisionMap).extend
        (Bs.map CollisionBlock.toCollisionMap)).keys.card
  have he : (fun σ : ℕ → CollisionBlock α k => (cftpTable σ n).keys.card) =
      f ∘ (fun σ => samples σ (n + 1)) := by
    funext σ
    rw [Function.comp_apply, samples_succ_head]
    rfl
  rw [he]
  exact (measurable_of_countable f).comp (measurable_samples_top (n + 1))

theorem measurable_oldExceptionEntries (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => oldExceptionEntries σ n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_cftpTable_keys_card n

theorem measurable_blockTableStatistic {β : Type*} [MeasurableSpace β]
    (g : CollisionBlock α k → ℕ → ℕ → β) (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k =>
      g (σ n) (cftpTable σ n).keys.card (oldExceptionEntries σ n)) := by
  exact (measurable_of_countable (fun v : CollisionBlock α k × (ℕ × ℕ) =>
    g v.1 v.2.1 v.2.2)).comp ((measurable_pi_apply n).prodMk
      ((measurable_cftpTable_keys_card n).prodMk (measurable_oldExceptionEntries n)))

theorem measurable_blockDictionaryOps (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => blockDictionaryOps σ n) := by
  exact measurable_blockTableStatistic (fun B d old =>
    3 * B.word.length + 3 * B.word.toFinset.card + 1 +
      if n = 0 then 3 * B.toCollisionMap.exempt.card
      else 1 + 3 * B.toCollisionMap.exempt.card + d + old) n

theorem measurable_blockPeakEntries (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => blockPeakEntries σ n) := by
  exact measurable_blockTableStatistic (fun B d old =>
    old + max (B.word.toFinset.card + B.toCollisionMap.exempt.card)
      (B.toCollisionMap.exempt.card + d)) n

theorem measurable_dictionaryOps :
    Measurable (dictionaryOps (α := α) (k := k)) := by
  exact Measurable.ennreal_tsum (fun n =>
    ((measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp
      (measurable_blockDictionaryOps n)).mul
        (measurable_requestIndicator cftpTime_isStoppingTime n))

theorem measurable_peakDictionaryEntries :
    Measurable (peakDictionaryEntries (α := α) (k := k)) := by
  exact Measurable.iSup (fun n =>
    ((measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp
      (measurable_blockPeakEntries n)).mul
        (measurable_requestIndicator cftpTime_isStoppingTime n))

theorem measurable_peakStoredLabels :
    Measurable (peakStoredLabels (α := α) (k := k)) :=
  (measurable_const.mul measurable_peakDictionaryEntries).add measurable_const

variable [MeasurableSpace α] [MeasurableSingletonClass α]

def oracleDictionaryOps (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : ℝ≥0∞ :=
  dictionaryOps (decodedBlocks k hk ω)

def oraclePeakDictionaryEntries (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : ℝ≥0∞ :=
  peakDictionaryEntries (decodedBlocks k hk ω)

def oraclePeakStoredLabels (k : ℕ) (hk : 0 < k) (ω : ℕ → α) : ℝ≥0∞ :=
  peakStoredLabels (decodedBlocks k hk ω)

theorem measurable_oracleDictionaryOps (hk : 0 < k) :
    Measurable (oracleDictionaryOps (α := α) k hk) :=
  measurable_dictionaryOps.comp (measurable_decodedBlocks hk)

theorem measurable_oraclePeakDictionaryEntries (hk : 0 < k) :
    Measurable (oraclePeakDictionaryEntries (α := α) k hk) :=
  measurable_peakDictionaryEntries.comp (measurable_decodedBlocks hk)

theorem measurable_oraclePeakStoredLabels (hk : 0 < k) :
    Measurable (oraclePeakStoredLabels (α := α) k hk) :=
  measurable_peakStoredLabels.comp (measurable_decodedBlocks hk)

theorem oracle_bookkeeping_mean_le (p : PMF α) (hk : 0 < k)
    (f : (ℕ → CollisionBlock α k) → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ σ, f σ ≤ c * stoppedBlockCalls σ) :
    (∫⁻ ω, f (decodedBlocks k hk ω) ∂iidStream p) ≤
      c * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p := by
  calc
    (∫⁻ ω, f (decodedBlocks k hk ω) ∂iidStream p) ≤
        ∫⁻ ω, c * ENat.toENNReal (oracleCallTime k ω) ∂iidStream p := by
      apply lintegral_mono_ae
      filter_upwards [iidStream_ae_oracleCallTime_eq p hk] with ω hω
      rw [hω]
      exact hf _
    _ = _ := lintegral_const_mul c
      (measurable_stoppingTimeENNReal (oracleCallTime_isStoppingTime k))

theorem oracleDictionaryOps_mean_le_calls (p : PMF α) (hk : 0 < k) :
    (∫⁻ ω, oracleDictionaryOps k hk ω ∂iidStream p) ≤
      13 * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p :=
  oracle_bookkeeping_mean_le p hk dictionaryOps 13 dictionaryOps_le_stoppedBlockCalls

theorem oraclePeakDictionaryEntries_mean_le_calls (p : PMF α) (hk : 0 < k) :
    (∫⁻ ω, oraclePeakDictionaryEntries k hk ω ∂iidStream p) ≤
      3 * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p :=
  oracle_bookkeeping_mean_le p hk peakDictionaryEntries 3 peakDictionaryEntries_le_stoppedBlockCalls

theorem oraclePeakStoredLabels_mean_le_calls (p : PMF α) (hk : 0 < k) :
    (∫⁻ ω, oraclePeakStoredLabels k hk ω ∂iidStream p) ≤
      12 * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p :=
  oracle_bookkeeping_mean_le p hk peakStoredLabels 12 peakStoredLabels_le_stoppedBlockCalls

theorem oracleDictionaryOps_collision_order_bound (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, oracleDictionaryOps k (by omega) ω ∂iidStream p) ≤
      ENNReal.ofReal (13 * (k : ℝ) * coalescenceConstant k / collisionScale p k) := by
  calc
    _ ≤ 13 * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p :=
      oracleDictionaryOps_mean_le_calls p (by omega)
    _ ≤ 13 * ENNReal.ofReal ((k : ℝ) * coalescenceConstant k / collisionScale p k) :=
      mul_le_mul' le_rfl (oracleCost_collision_order_bound p hk)
    _ = _ := by
      rw [show (13 : ℝ≥0∞) = ENNReal.ofReal 13 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 13)]
      congr 1
      ring

theorem oraclePeakDictionaryEntries_collision_order_bound (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, oraclePeakDictionaryEntries k (by omega) ω ∂iidStream p) ≤
      ENNReal.ofReal (3 * (k : ℝ) * coalescenceConstant k / collisionScale p k) := by
  calc
    _ ≤ 3 * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p :=
      oraclePeakDictionaryEntries_mean_le_calls p (by omega)
    _ ≤ 3 * ENNReal.ofReal ((k : ℝ) * coalescenceConstant k / collisionScale p k) :=
      mul_le_mul' le_rfl (oracleCost_collision_order_bound p hk)
    _ = _ := by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring

theorem oracleDictionaryOps_mean_ne_top (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, oracleDictionaryOps k (by omega) ω ∂iidStream p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (oracleDictionaryOps_collision_order_bound p hk)

theorem oraclePeakStoredLabels_collision_order_bound (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, oraclePeakStoredLabels k (by omega) ω ∂iidStream p) ≤
      ENNReal.ofReal (12 * (k : ℝ) * coalescenceConstant k / collisionScale p k) := by
  calc
    _ ≤ 12 * ∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p :=
      oraclePeakStoredLabels_mean_le_calls p (by omega)
    _ ≤ 12 * ENNReal.ofReal ((k : ℝ) * coalescenceConstant k / collisionScale p k) :=
      mul_le_mul' le_rfl (oracleCost_collision_order_bound p hk)
    _ = _ := by
      rw [show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12)]
      congr 1
      ring

theorem oraclePeakStoredLabels_mean_ne_top (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, oraclePeakStoredLabels k (by omega) ω ∂iidStream p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (oraclePeakStoredLabels_collision_order_bound p hk)

theorem oraclePeakDictionaryEntries_mean_ne_top (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, oraclePeakDictionaryEntries k (by omega) ω ∂iidStream p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (oraclePeakDictionaryEntries_collision_order_bound p hk)

theorem oracleDictionaryOps_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun ω => (oracleDictionaryOps k (by omega) ω).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top (measurable_oracleDictionaryOps (by omega)).aemeasurable
    (oracleDictionaryOps_mean_ne_top p hk)

theorem oraclePeakDictionaryEntries_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun ω => (oraclePeakDictionaryEntries k (by omega) ω).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top (measurable_oraclePeakDictionaryEntries (by omega)).aemeasurable
    (oraclePeakDictionaryEntries_mean_ne_top p hk)

theorem oraclePeakStoredLabels_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun ω => (oraclePeakStoredLabels k (by omega) ω).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top (measurable_oraclePeakStoredLabels (by omega)).aemeasurable
    (oraclePeakStoredLabels_mean_ne_top p hk)

end ProbabilityPowering

import ProbabilityPowering.UniformPowerPairSurvival
import ProbabilityPowering.UniformPowerMapBasics

set_option autoImplicit false

/-! # Exact finite-time pair survival and the coalescence lower bound

Finite IID lists establish the forward pair law. Only deterministic-length
reversal transfers it to the backward sampler; no pathwise identification of
the forward and backward stopping processes is used.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

local instance pairListMeasurable (n k : ℕ) :
    MeasurableSpace (List (CollisionBlock (Fin (n + 1)) k)) := ⊤

theorem uniformPair_forward_list_probability (n k : ℕ) (hk : 0 < k) (m : ℕ)
    (a b : Fin (n + 1)) :
    (iidList (collisionBlockLaw (uniformSource n) k hk) m).toMeasure
      {Bs | CollisionMap.forward (Bs.map CollisionBlock.toCollisionMap) a ≠
        CollisionMap.forward (Bs.map CollisionBlock.toCollisionMap) b} =
      if a = b then 0 else ENNReal.ofReal (uniformPowerPairSurvival n k hk) ^ m := by
  induction m generalizing a b with
  | zero =>
    by_cases hab : a = b <;> simp [iidList, PMF.toMeasure_pure, Set.indicator, hab]
  | succ m ih =>
    by_cases hab : a = b
    · subst b
      simp
    · rw [if_neg hab, iidList, PMF.toMeasure_bind_apply _ _ _
        MeasurableSpace.measurableSet_top]
      simp_rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
        MeasurableSpace.measurableSet_top]
      simp only [Set.preimage_setOf_eq, List.map_cons, CollisionMap.forward_cons,
        Function.comp_apply]
      change (∑' B, collisionBlockLaw (uniformSource n) k hk B *
        (iidList (collisionBlockLaw (uniformSource n) k hk) m).toMeasure
          {Bs | CollisionMap.forward (Bs.map CollisionBlock.toCollisionMap)
              (B.toCollisionMap.eval a) ≠
            CollisionMap.forward (Bs.map CollisionBlock.toCollisionMap)
              (B.toCollisionMap.eval b)}) = _
      simp_rw [ih]
      calc
        _ = (∑' B, ({B : CollisionBlock (Fin (n + 1)) k |
            B.toCollisionMap.eval a ≠ B.toCollisionMap.eval b}).indicator
              (collisionBlockLaw (uniformSource n) k hk) B) *
              ENNReal.ofReal (uniformPowerPairSurvival n k hk) ^ m := by
          rw [← ENNReal.tsum_mul_right]
          apply tsum_congr
          intro B
          by_cases he : B.toCollisionMap.eval a = B.toCollisionMap.eval b <;>
            simp [Set.indicator, he]
        _ = (collisionBlockLaw (uniformSource n) k hk).toMeasure
            {B | B.toCollisionMap.eval a ≠ B.toCollisionMap.eval b} *
              ENNReal.ofReal (uniformPowerPairSurvival n k hk) ^ m := by
          rw [PMF.toMeasure_apply_eq_tsum]
        _ = _ := by
          rw [uniformBlock_pair_separation_eq n k hk a b hab, pow_succ]
          ring

theorem uniformPair_forward_probability (n k : ℕ) (hk : 0 < k) (m : ℕ)
    (a b : Fin (n + 1)) (hab : a ≠ b) :
    iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | CollisionMap.forward ((samples σ m).map CollisionBlock.toCollisionMap) a ≠
        CollisionMap.forward ((samples σ m).map CollisionBlock.toCollisionMap) b} =
      ENNReal.ofReal (uniformPowerPairSurvival n k hk) ^ m := by
  have h := uniformPair_forward_list_probability n k hk m a b
  rw [if_neg hab, ← iidStream_samples_law _ m,
    Measure.map_apply (measurable_samples_top m) MeasurableSpace.measurableSet_top] at h
  exact h

theorem uniformPowerMapTail_ge_pair (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (m : ℕ) :
    ENNReal.ofReal (uniformPowerPairSurvival n k hk) ^ m ≤
      uniformPowerMapTail n k hk m := by
  have hab : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  cases m with
  | zero => simp [uniformPowerMapTail_zero]
  | succ m =>
    rw [uniformPowerMapTail_eq_blocks, cftpTime_tail_eq_forwardImage,
      ← uniformPair_forward_probability n k hk (m + 1) 0 (Fin.last n) hab]
    apply measure_mono
    intro σ hσ
    apply Finset.one_lt_card.mpr
    let f := CollisionMap.forward ((samples σ (m + 1)).map CollisionBlock.toCollisionMap)
    have hmem (x : Fin (n + 1)) : f x ∈ forwardBlockImage σ m := by
      change f x ∈ (forwardBlockImage σ m : Set (Fin (n + 1)))
      rw [← forwardBlockImage_range]
      exact Set.mem_range_self x
    exact ⟨f 0, hmem 0, f (Fin.last n), hmem (Fin.last n), hσ⟩

/-- Merger probability of the same actual one-block map used by the sampler. -/
def uniformPowerPairMerger (n k : ℕ) (hk : 0 < k) : ℝ :=
  (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
    {B | B.toCollisionMap.eval 0 = B.toCollisionMap.eval (Fin.last n)}

theorem uniformPowerPairMerger_eq_one_sub (n k : ℕ) (hk : 0 < k) :
    uniformPowerPairMerger n k hk = 1 - uniformPowerPairSurvival n k hk := by
  have he : {B : CollisionBlock (Fin (n + 1)) k |
      B.toCollisionMap.eval 0 = B.toCollisionMap.eval (Fin.last n)} =
      {B | B.toCollisionMap.eval 0 ≠ B.toCollisionMap.eval (Fin.last n)}ᶜ := by
    ext B
    simp
  rw [uniformPowerPairMerger, he, measureReal_compl (Set.to_countable _).measurableSet,
    probReal_univ]
  rfl

theorem uniformPowerPairMerger_pos (n k : ℕ) (hk : 0 < k) :
    0 < uniformPowerPairMerger n k hk := by
  rw [uniformPowerPairMerger_eq_one_sub]
  exact sub_pos.mpr (uniformPowerPairSurvival_lt_one n k hk)

theorem uniformBlock_pair_merger_eq (n k : ℕ) (hk : 0 < k)
    (a b : Fin (n + 1)) (hab : a ≠ b) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
      {B | B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      uniformPowerPairMerger n k hk := by
  rw [uniformPowerPairMerger_eq_one_sub]
  have he : {B : CollisionBlock (Fin (n + 1)) k |
      B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      {B | B.toCollisionMap.eval a ≠ B.toCollisionMap.eval b}ᶜ := by
    ext B
    simp
  rw [he, measureReal_compl (Set.to_countable _).measurableSet, probReal_univ,
    Measure.real, uniformBlock_pair_separation_eq n k hk a b hab,
    ENNReal.toReal_ofReal (uniformPowerPairSurvival_nonneg n k hk)]

theorem uniformPower_meanMapCount_ge_pair (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ENNReal.ofReal (1 / uniformPowerPairMerger n k hk) ≤
      meanMapCount (uniformSource n) k hk := by
  have hsub : 1 - ENNReal.ofReal (uniformPowerPairSurvival n k hk) =
      ENNReal.ofReal (uniformPowerPairMerger n k hk) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1
      (uniformPowerPairSurvival_nonneg n k hk), uniformPowerPairMerger_eq_one_sub]
  have hs := ENNReal.tsum_le_tsum (uniformPowerMapTail_ge_pair n k hn hk)
  rw [uniformPowerMapTail_tsum, ENNReal.tsum_geometric, hsub] at hs
  simpa only [one_div, ENNReal.ofReal_inv_of_pos (uniformPowerPairMerger_pos n k hk)] using hs

theorem uniformPower_meanMapCount_real_ge_pair (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) :
    1 / uniformPowerPairMerger n k (by omega) ≤
      (meanMapCount (uniformSource n) k (by omega)).toReal := by
  have h := ENNReal.toReal_mono (meanMapCount_ne_top (uniformSource n) hk)
    (uniformPower_meanMapCount_ge_pair n k hn (by omega))
  simpa only [ENNReal.toReal_ofReal (div_nonneg zero_le_one
    (uniformPowerPairMerger_pos n k (by omega)).le)] using h

theorem uniformPower_oracle_mean_ge_pair (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ENNReal.ofReal (1 / uniformPowerPairMerger n k hk) ≤
      ∫⁻ ω, ENat.toENNReal (uniformPowerMapCount n k hk ω) ∂iidStream (uniformSource n) := by
  change _ ≤ ∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω))
    ∂iidStream (uniformSource n)
  rw [← meanMapCount_eq_decodedTime]
  exact uniformPower_meanMapCount_ge_pair n k hn hk

end ProbabilityPowering

import ProbabilityPowering.EarlyIntersectionProbability
import ProbabilityPowering.PrefixMeanDivergence
import ProbabilityPowering.UniformPowerMapBasics
import ProbabilityPowering.IntersectionImageBridge

set_option autoImplicit false

/-! # Earlier coalescence vanishes for the actual backward sampler

The survivor inclusion is pathwise only for the forward image. Its transfer
to the backward stopping time uses the proved fixed-length reversal law.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

local instance earlyCoalescenceMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

theorem uniformOraclePrefixCard_eq_survivors (n k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (ω : ℕ → Fin (n + 1)) :
    uniformOraclePrefixCard n k m hk ω =
      (blockSurvivors (decodedBlocks k hk ω) (m - 1)).card := by
  cases m with
  | zero => omega
  | succ l =>
    exact congrArg Finset.card (blockSurvivors_eq_subsetVectorIntersection
      (decodedBlocks k hk ω) l).symm

theorem uniformOraclePrefixCard_le_image (n k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (ω : ℕ → Fin (n + 1)) :
    uniformOraclePrefixCard n k m hk ω ≤
      (forwardBlockImage (decodedBlocks k hk ω) (m - 1)).card := by
  rw [uniformOraclePrefixCard_eq_survivors n k m hk hm]
  exact Finset.card_le_card (CollisionMap.survivingOriginal_subset_forwardImage _ _)

theorem uniformPowerMapCDF_forward_image (n k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    uniformPowerMapCDF n k hk m = (iidStream (uniformSource n)).real
      {ω | (forwardBlockImage (decodedBlocks k hk ω) (m - 1)).card = 1} := by
  let E := {ω : ℕ → Fin (n + 1) |
    (forwardBlockImage (decodedBlocks k hk ω) (m - 1)).card = 1}
  have hE : MeasurableSet E :=
    ((Set.to_countable {S : Finset (Fin (n + 1)) | S.card = 1}).measurableSet).preimage
      ((measurable_forwardBlockImage (m - 1)).comp (measurable_decodedBlocks hk))
  have ht : uniformPowerMapTail n k hk m = iidStream (uniformSource n) Eᶜ := by
    rw [uniformPowerMapTail_eq_blocks]
    have htmap := cftpTime_tail_eq_forwardImage (uniformSource n) hk (m - 1)
    rw [Nat.sub_add_cancel hm] at htmap
    rw [htmap]
    have hmeas : MeasurableSet {σ : ℕ → CollisionBlock (Fin (n + 1)) k |
        1 < (forwardBlockImage σ (m - 1)).card} :=
      ((Set.to_countable {S : Finset (Fin (n + 1)) | 1 < S.card}).measurableSet).preimage
        (measurable_forwardBlockImage (m - 1))
    rw [← decodedBlocks_law (uniformSource n) hk,
      Measure.map_apply (measurable_decodedBlocks hk) hmeas]
    congr 1
    ext ω
    have hp := Finset.card_pos.mpr (forwardBlockImage_nonempty (decodedBlocks k hk ω) (m - 1))
    change (1 < (forwardBlockImage (decodedBlocks k hk ω) (m - 1)).card) ↔
      ¬ (forwardBlockImage (decodedBlocks k hk ω) (m - 1)).card = 1
    omega
  rw [uniformPowerMapCDF_eq_one_sub_tail, ht]
  change 1 - (iidStream (uniformSource n)).real Eᶜ = _
  rw [measureReal_compl hE, probReal_univ]
  change 1 - (1 - (iidStream (uniformSource n)).real E) = (iidStream (uniformSource n)).real E
  ring

theorem uniformPowerMapCDF_le_small_prefix (n k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    uniformPowerMapCDF n k hk m ≤ (iidStream (uniformSource n)).real
      {ω | uniformOraclePrefixCard n k m hk ω ≤ 1} := by
  rw [uniformPowerMapCDF_forward_image n k m hk hm]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  exact (uniformOraclePrefixCard_le_image n k m hk hm ω).trans_eq hω

theorem uniformPowerMapCDF_zero (n k : ℕ) (hk : 0 < k) :
    uniformPowerMapCDF n k hk 0 = 0 := by
  rw [uniformPowerMapCDF_eq_one_sub_tail, uniformPowerMapTail_zero]
  norm_num

theorem tendsto_uniformPowerMapCDF_early (k m : ℕ) (hk : 2 ≤ k) (hmk : m < k) :
    Tendsto (fun n => uniformPowerMapCDF n k (by omega) m) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    simpa only [uniformPowerMapCDF_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  · exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => uniformPowerMapCDF_le_small_prefix n k m (by omega) (by omega))
      (tendsto_uniformOraclePrefix_small k m hk (by omega) hmk)

theorem uniformPowerMapCount_lt_iff_le_pred (n k : ℕ) (hk : 0 < k)
    (ω : ℕ → Fin (n + 1)) :
    uniformPowerMapCount n k hk ω < (k : ℕ) ↔
      uniformPowerMapCount n k hk ω ≤ (k - 1 : ℕ) := by
  cases uniformPowerMapCount n k hk ω with
  | top => simp
  | coe t =>
    change (t : WithTop ℕ) < (k : WithTop ℕ) ↔
      (t : WithTop ℕ) ≤ ((k - 1 : ℕ) : WithTop ℕ)
    constructor
    · intro h
      have ht : t < k := WithTop.coe_lt_coe.mp h
      have hnat : t ≤ k - 1 := by omega
      exact_mod_cast hnat
    · intro h
      have ht : t ≤ k - 1 := WithTop.coe_le_coe.mp h
      have hnat : t < k := by omega
      exact_mod_cast hnat

theorem tendsto_uniformPower_early_coalescence (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => (iidStream (uniformSource n)).real
      {ω | uniformPowerMapCount n k (by omega) ω < (k : ℕ)}) atTop (𝓝 0) := by
  simpa only [uniformPowerMapCount_lt_iff_le_pred, uniformPowerMapCDF] using
    tendsto_uniformPowerMapCDF_early k (k - 1) hk (by omega)

end ProbabilityPowering

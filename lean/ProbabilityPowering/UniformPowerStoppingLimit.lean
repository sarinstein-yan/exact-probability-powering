import ProbabilityPowering.UniformPowerEarlyCoalescence
import ProbabilityPowering.UniformPowerTailLimit
import ProbabilityPowering.UniformCost

set_option autoImplicit false

/-! # General-power stopping masses, mean and original draw-cost limit -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem uniformPowerMapMass_succ (n k m : ℕ) (hk : 0 < k) :
    uniformPowerMapMass n k hk (m + 1) =
      uniformPowerMapCDF n k hk (m + 1) - uniformPowerMapCDF n k hk m := by
  have he : {ω | uniformPowerMapCount n k hk ω = (m + 1 : ℕ)} =
      {ω | uniformPowerMapCount n k hk ω ≤ (m + 1 : ℕ)} \
        {ω | uniformPowerMapCount n k hk ω ≤ (m : ℕ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_diff]
    cases uniformPowerMapCount n k hk ω with
    | top =>
      constructor
      · intro h; exact False.elim (WithTop.top_ne_coe h)
      · rintro ⟨h, _⟩; exact False.elim ((not_le.mpr (WithTop.coe_lt_top (m + 1))) h)
    | coe t =>
      change ((t : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ)) ↔
        (t : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) ∧ ¬ (t : WithTop ℕ) ≤ (m : WithTop ℕ)
      constructor
      · intro h
        have ht : t = m + 1 := WithTop.coe_inj.mp h
        subst t
        exact ⟨le_rfl, not_le.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m))⟩
      · rintro ⟨hle, hn⟩
        have hle' : t ≤ m + 1 := WithTop.coe_le_coe.mp hle
        have hn' : ¬ t ≤ m := fun h => hn (WithTop.coe_le_coe.mpr h)
        have ht : t = m + 1 := by omega
        exact congrArg (fun q : ℕ => (q : WithTop ℕ)) ht
  have hs : {ω | uniformPowerMapCount n k hk ω ≤ (m : ℕ)} ⊆
      {ω | uniformPowerMapCount n k hk ω ≤ (m + 1 : ℕ)} :=
    fun ω hω => hω.trans (WithTop.coe_le_coe.mpr (Nat.le_succ m))
  rw [uniformPowerMapMass, he, measureReal_diff (μ := iidStream (uniformSource n)) hs
    (measurableSet_uniformPowerMapCDF n k hk m)]
  rfl

theorem tendsto_uniformPowerMapMass_critical (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMapMass n k (by omega) k) atTop
      (𝓝 (uniformPowerCoalescenceConstant k)) := by
  have h := (tendsto_uniformPowerMapCDF_critical k hk).sub
    (tendsto_uniformPowerMapCDF_early k (k - 1) hk (by omega))
  have he (n : ℕ) : uniformPowerMapMass n k (by omega) k =
      uniformPowerMapCDF n k (by omega) k - uniformPowerMapCDF n k (by omega) (k - 1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      uniformPowerMapMass_succ n k (k - 1) (by omega)
  simpa only [← he, sub_zero] using h

theorem tendsto_uniformPowerMapMass_next (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMapMass n k (by omega) (k + 1)) atTop
      (𝓝 (1 - uniformPowerCoalescenceConstant k)) := by
  simpa only [uniformPowerMapMass_succ] using
    (tendsto_uniformPowerMapCDF_next k hk).sub (tendsto_uniformPowerMapCDF_critical k hk)

/-- The actual original-oracle expectation, with infinity retained before integration. -/
def uniformPowerMeanMapCount (n k : ℕ) (hk : 0 < k) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (uniformPowerMapCount n k hk ω) ∂iidStream (uniformSource n)).toReal

theorem uniformPowerMeanMapCount_eq_blockMean (n k : ℕ) (hk : 0 < k) :
    uniformPowerMeanMapCount n k hk = (meanMapCount (uniformSource n) k hk).toReal := by
  rw [meanMapCount_eq_decodedTime]
  rfl

theorem uniformPowerMeanMapCount_ne_top (n k : ℕ) (hk : 2 ≤ k) :
    (∫⁻ ω, ENat.toENNReal (uniformPowerMapCount n k (by omega) ω)
      ∂iidStream (uniformSource n)) ≠ ⊤ := by
  change (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k (by omega) ω))
    ∂iidStream (uniformSource n)) ≠ ⊤
  rw [← meanMapCount_eq_decodedTime]
  exact meanMapCount_ne_top (uniformSource n) hk

theorem uniformPowerMeanMapCount_eq_integral (n k : ℕ) (hk : 2 ≤ k) :
    uniformPowerMeanMapCount n k (by omega) =
      ∫ ω, (ENat.toENNReal (uniformPowerMapCount n k (by omega) ω)).toReal
        ∂iidStream (uniformSource n) := by
  symm
  apply integral_toReal
  · exact ((measurable_stoppingTimeENNReal cftpTime_isStoppingTime).comp
      (measurable_decodedBlocks (by omega : 0 < k))).aemeasurable
  · exact ae_lt_top ((measurable_stoppingTimeENNReal cftpTime_isStoppingTime).comp
      (measurable_decodedBlocks (by omega : 0 < k))) (uniformPowerMeanMapCount_ne_top n k hk)

theorem uniformPowerMeanMapCount_split (n k : ℕ) (hk : 2 ≤ k) :
    uniformPowerMeanMapCount n k (by omega) =
      (∑ m ∈ Finset.range k, (uniformPowerMapTail n k (by omega) m).toReal) +
        (1 - uniformPowerMapCDF n k (by omega) k) + uniformPowerTailRemainder n k (by omega) := by
  have hs : Summable (fun m : ℕ => (uniformPowerMapTail n k (by omega) m).toReal) := by
    apply ENNReal.summable_toReal
    rw [uniformPowerMapTail_tsum]
    exact meanMapCount_ne_top (uniformSource n) hk
  have he := hs.sum_add_tsum_nat_add (k + 1)
  have hm : uniformPowerMeanMapCount n k (by omega) =
      ∑' m : ℕ, (uniformPowerMapTail n k (by omega) m).toReal := by
    rw [uniformPowerMeanMapCount_eq_blockMean, ← uniformPowerMapTail_tsum,
      ENNReal.tsum_toReal_eq (uniformPowerMapTail_ne_top n k (by omega))]
  have hr : uniformPowerTailRemainder n k (by omega) =
      ∑' m : ℕ, (uniformPowerMapTail n k (by omega) (m + (k + 1))).toReal := by
    rw [uniformPowerTailRemainder_eq_real_tsum]
    apply tsum_congr
    intro m
    rw [Nat.add_comm]
  rw [hm, ← he, ← hr, Finset.sum_range_succ, uniformPowerMapCDF_eq_one_sub_tail]
  ring

theorem tendsto_uniformPowerMapTail_early (k m : ℕ) (hk : 2 ≤ k) (hmk : m < k) :
    Tendsto (fun n => (uniformPowerMapTail n k (by omega) m).toReal) atTop (𝓝 (1 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_uniformPowerMapCDF_early k m hk hmk)
  simpa only [uniformPowerMapCDF_eq_one_sub_tail, sub_sub_cancel, sub_zero] using h

theorem tendsto_uniformPowerMeanMapCount (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMeanMapCount n k (by omega)) atTop
      (𝓝 ((k : ℝ) + 1 - uniformPowerCoalescenceConstant k)) := by
  have hs : Tendsto (fun n => ∑ m ∈ Finset.range k,
      (uniformPowerMapTail n k (by omega) m).toReal) atTop (𝓝 (k : ℝ)) := by
    have h := tendsto_finset_sum (Finset.range k)
      (fun m hm => tendsto_uniformPowerMapTail_early k m hk (Finset.mem_range.mp hm))
    simpa using h
  have h := (hs.add ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_uniformPowerMapCDF_critical k hk))).add
    (tendsto_uniformPowerTailRemainder k hk)
  convert h using 1
  · funext n
    exact uniformPowerMeanMapCount_split n k hk
  · ring

theorem uniformPowerMeanOracleCost_wald (n k : ℕ) (hk : 0 < k) :
    meanOracleCost (uniformSource n) k =
      meanCollisionTime (uniformSource n) k * uniformPowerMeanMapCount n k hk := by
  rw [meanOracleCost_wald (uniformSource n) hk]
  rfl

theorem tendsto_uniformPowerMeanOracleCost_ratio (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => meanOracleCost (uniformSource n) k / uniformPowerScale n k) atTop
      (𝓝 (((k : ℝ) + 1 - uniformPowerCoalescenceConstant k) *
        ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ))))) := by
  have h := (tendsto_uniformPowerMeanMapCount k hk).mul (tendsto_uniformPower_mean_ratio k (by omega))
  convert h using 1
  funext n
  rw [uniformPowerMeanOracleCost_wald n k (by omega)]
  ring

end ProbabilityPowering

import ProbabilityPowering.NatTailExpectation
import ProbabilityPowering.UniformPowerContraction
import ProbabilityPowering.TailMean
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-! # Source-uniform integrability of the actual CFTP map count

The underlying sample spaces may vary with the source's support. We therefore
state the uniform tail-expectation criterion explicitly, on the original IID
oracles, with one cutoff for every uniform population size. The stronger bound
below in fact holds for every countable source at a fixed power.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

def oracleCftpTruncatedMean (p : PMF α) (k : ℕ) (hk : 0 < k) (R : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (if (R : WithTop ℕ) < cftpTime (decodedBlocks k hk ω)
    then ENat.toENNReal (cftpTime (decodedBlocks k hk ω)) else 0) ∂iidStream p

theorem oracleCftpTruncatedMean_ne_top (p : PMF α) (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    oracleCftpTruncatedMean p k (by omega) R ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  apply le_trans _ (oracle_meanMapCount_le p hk)
  apply lintegral_mono
  intro ω
  dsimp only
  split_ifs
  · exact le_rfl
  · exact zero_le _

omit [Countable α] [MeasurableSingletonClass α] in
theorem oracleCftpTruncatedMean_antitone (p : PMF α) (k : ℕ) (hk : 0 < k) :
    Antitone (oracleCftpTruncatedMean p k hk) := by
  intro R S hRS
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases hS : (S : WithTop ℕ) < cftpTime (decodedBlocks k hk ω)
  · have hR := (WithTop.coe_le_coe.mpr hRS).trans_lt hS
    rw [if_pos hS]
    exact le_of_eq (if_pos hR).symm
  · simp only [if_neg hS, zero_le]

theorem oracleCftpTruncatedMean_geometric (p : PMF α) (k : ℕ) (hk : 2 ≤ k) (L : ℕ) :
    oracleCftpTruncatedMean p k (by omega) (k + L) ≤
      ((k + L : ℕ) : ℝ≥0∞) * (uniformPowerImageBound k : ℝ≥0∞) *
          ENNReal.ofReal (pairContractionRho k) ^ L +
        (uniformPowerImageBound k : ℝ≥0∞) * ENNReal.ofReal (pairContractionRho k) ^ L *
          (1 - ENNReal.ofReal (pairContractionRho k))⁻¹ := by
  have hb (j : ℕ) : iidStream p
      {ω | (k + j : ℕ) < cftpTime (decodedBlocks k (by omega) ω)} ≤
      (uniformPowerImageBound k : ℝ≥0∞) * ENNReal.ofReal (pairContractionRho k) ^ j := by
    simpa only [uniformPowerImageBound, Nat.cast_add, Nat.cast_pow] using
      (oracle_cftpTime_geometric_tail p hk j).trans (min_le_right _ _)
  rw [oracleCftpTruncatedMean, lintegral_enat_truncated _ _
    (fun j => (measurableSet_cftpTime_tail j).preimage (measurable_decodedBlocks (by omega)))]
  apply add_le_add
  · simpa only [mul_assoc] using mul_le_mul_right (hb L) ((k + L : ℕ) : ℝ≥0∞)
  · calc
      _ ≤ ∑' j : ℕ, (uniformPowerImageBound k : ℝ≥0∞) *
          ENNReal.ofReal (pairContractionRho k) ^ (L + j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        simpa only [Nat.add_assoc] using hb (L + j)
      _ = _ := by
        simp_rw [pow_add, ← mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

def cftpUniformTailBound (k L : ℕ) : ℝ :=
  ((k : ℝ) + L) * (uniformPowerImageBound k : ℝ) * pairContractionRho k ^ L +
    (uniformPowerImageBound k : ℝ) * pairContractionRho k ^ L / (1 - pairContractionRho k)

theorem oracleCftpTruncatedMean_real_le (p : PMF α) (k : ℕ) (hk : 2 ≤ k) (L : ℕ) :
    (oracleCftpTruncatedMean p k (by omega) (k + L)).toReal ≤ cftpUniformTailBound k L := by
  have hn := pairContractionRho_lt_one (show 0 < k by omega)
  have h0 := pairContractionRho_nonneg (show 0 < k by omega)
  have he : 1 - ENNReal.ofReal (pairContractionRho k) = ENNReal.ofReal (1 - pairContractionRho k) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h0]
  have hz : ENNReal.ofReal (1 - pairContractionRho k) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hn))
  have h := oracleCftpTruncatedMean_geometric p k hk L
  rw [he] at h
  have hf : ((k + L : ℕ) : ℝ≥0∞) * (uniformPowerImageBound k : ℝ≥0∞) *
      ENNReal.ofReal (pairContractionRho k) ^ L +
      (uniformPowerImageBound k : ℝ≥0∞) * ENNReal.ofReal (pairContractionRho k) ^ L *
      (ENNReal.ofReal (1 - pairContractionRho k))⁻¹ ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simpa only [cftpUniformTailBound,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hn).le, div_eq_mul_inv] using hreal

theorem tendsto_cftpUniformTailBound (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (cftpUniformTailBound k) atTop (𝓝 0) := by
  have h0 := pairContractionRho_nonneg (show 0 < k by omega)
  have h1 := pairContractionRho_lt_one (show 0 < k by omega)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hnp := tendsto_self_mul_const_pow_of_lt_one h0 h1
  have he (L : ℕ) : cftpUniformTailBound k L =
      (uniformPowerImageBound k : ℝ) *
        ((k : ℝ) * pairContractionRho k ^ L + (L : ℝ) * pairContractionRho k ^ L) +
      (uniformPowerImageBound k : ℝ) * pairContractionRho k ^ L / (1 - pairContractionRho k) := by
    unfold cftpUniformTailBound
    ring
  change Tendsto (fun L => cftpUniformTailBound k L) atTop (𝓝 0)
  simp_rw [he]
  simpa only [mul_zero, add_zero, zero_div] using
    (((hp.const_mul (k : ℝ)).add hnp).const_mul (uniformPowerImageBound k : ℝ)).add
      ((hp.const_mul (uniformPowerImageBound k : ℝ)).div_const (1 - pairContractionRho k))

/-- One cutoff works for every population size on its own original sample
space. This is the uniform tail-expectation criterion, not merely bounded means. -/
theorem uniformOracle_mapCount_uniformly_integrable (k : ℕ) (hk : 2 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ n M : ℕ, R ≤ M →
      (oracleCftpTruncatedMean (uniformSource n) k (by omega) M).toReal < ε := by
  intro ε hε
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
    ((tendsto_cftpUniformTailBound k hk).eventually (gt_mem_nhds hε))
  refine ⟨k + L, ?_⟩
  intro n M hM
  apply lt_of_le_of_lt _ (hL L le_rfl)
  exact (ENNReal.toReal_mono (oracleCftpTruncatedMean_ne_top (uniformSource n) k hk (k + L))
    (oracleCftpTruncatedMean_antitone (uniformSource n) k (by omega) hM)).trans
      (oracleCftpTruncatedMean_real_le (uniformSource n) k hk L)

end ProbabilityPowering

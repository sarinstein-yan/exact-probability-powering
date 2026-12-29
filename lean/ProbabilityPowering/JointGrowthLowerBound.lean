import ProbabilityPowering.PairMergerCutoff
import ProbabilityPowering.JointGrowthDecay
import ProbabilityPowering.BinaryBoundary
import ProbabilityPowering.RemainingEmbedding
import Mathlib.Topology.Order.LiminfLimsup

set_option autoImplicit false

/-! # Simultaneous-growth lower bound for the original sampler

The natural population is exactly ceil(exp(9*k/25)). Extended expectations
are retained until finiteness is proved. The zero-power value only completes
the sequence at an index outside the theorem's positive-power domain.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def jointGrowthMeanMapCount (k : ℕ) : ℝ≥0∞ :=
  if hk : 0 < k then meanMapCount (uniformSource (jointGrowthPopulation k - 1)) k hk else 0

theorem jointGrowthPopulation_pos (k : ℕ) : 0 < jointGrowthPopulation k := by
  have h := (Real.exp_pos (jointGrowthC * (k : ℝ))).trans_le
    (Nat.le_ceil (Real.exp (jointGrowthC * (k : ℝ))))
  exact_mod_cast h

theorem jointGrowth_source_card (k : ℕ) :
    Fintype.card (Fin (jointGrowthPopulation k - 1 + 1)) = jointGrowthPopulation k := by
  rw [Fintype.card_fin, Nat.sub_add_cancel (jointGrowthPopulation_pos k)]

theorem jointGrowthMeanMapCount_eq (k : ℕ) (hk : 0 < k) :
    jointGrowthMeanMapCount k =
      ∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω))
        ∂iidStream (uniformSource (jointGrowthPopulation k - 1)) := by
  rw [jointGrowthMeanMapCount, dif_pos hk, meanMapCount_eq_decodedTime]

theorem jointGrowthMeanMapCount_ne_top (k : ℕ) (hk : 2 ≤ k) :
    jointGrowthMeanMapCount k ≠ ⊤ := by
  rw [jointGrowthMeanMapCount, dif_pos (show 0 < k by omega)]
  exact meanMapCount_ne_top _ hk

theorem jointGrowth_pairMerger_le (k : ℕ) (hk : 4 ≤ k) :
    uniformPowerPairMerger (jointGrowthPopulation k - 1) k (by omega) ≤
      jointGrowthAnalyticUpper k := by
  have hpop := jointGrowthPopulation_ge_four k hk
  have hd := uniformPowerPairMerger_cutoff (jointGrowthPopulation k - 1) k
    (by omega) (by omega) (jointGrowthA * (k : ℝ))
    (mul_nonneg (by norm_num [jointGrowthA]) (Nat.cast_nonneg k))
  have hcut : 2 * (jointGrowthA * (k : ℝ)) = (3 / 4 : ℝ) * k := by
    unfold jointGrowthA
    ring
  rw [show jointGrowthPopulation k - 1 - 1 = jointGrowthPopulation k - 2 by omega,
    hcut] at hd
  have hfirst := jointGrowth_first_bound k (by omega)
  apply hd.trans
  unfold jointGrowthAnalyticUpper
  exact add_le_add (add_le_add hfirst le_rfl) le_rfl

theorem jointGrowthMeanMapCount_ge_envelope (k : ℕ) (hk : 4 ≤ k) :
    1 / jointGrowthAnalyticUpper k ≤ (jointGrowthMeanMapCount k).toReal := by
  have hpop := jointGrowthPopulation_ge_four k hk
  have hrec := one_div_le_one_div_of_le
    (uniformPowerPairMerger_pos (jointGrowthPopulation k - 1) k (by omega))
    (jointGrowth_pairMerger_le k hk)
  have hmean := uniformPower_meanMapCount_real_ge_pair (jointGrowthPopulation k - 1) k
    (by omega) (by omega)
  rw [jointGrowthMeanMapCount, dif_pos (show 0 < k by omega)]
  exact hrec.trans hmean

theorem jointGrowthMeanMapCount_scaled_lower (k : ℕ) (hk : 4 ≤ k) :
    1 / (jointGrowthBase ^ k * jointGrowthAnalyticUpper k) ≤
      (jointGrowthMeanMapCount k).toReal / jointGrowthBase ^ k := by
  have hb : 0 < jointGrowthBase ^ k := pow_pos (lt_trans (by norm_num) jointGrowthBase_gt_two) k
  have h := div_le_div_of_nonneg_right (jointGrowthMeanMapCount_ge_envelope k hk) hb.le
  convert h using 1
  ring

/-- The real epsilon formulation does not impose boundedness of the normalized
means. It includes the possibility that their extended liminf is infinite. -/
theorem jointGrowthMeanMapCount_eventual_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) - ε ≤
      (jointGrowthMeanMapCount k).toReal / jointGrowthBase ^ k := by
  have hnear := (tendsto_order.mp tendsto_jointGrowthAnalyticUpper_reciprocal_scaled).1
    ((1 / 2 : ℝ) - ε) (by linarith)
  filter_upwards [eventually_ge_atTop 4, hnear] with k hk hnear
  exact hnear.le.trans (jointGrowthMeanMapCount_scaled_lower k hk)

theorem jointGrowthMeanMapCount_liminf :
    (1 / 2 : ℝ≥0∞) ≤ liminf
      (fun k : ℕ => jointGrowthMeanMapCount k / ENNReal.ofReal (jointGrowthBase ^ k)) atTop := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    tendsto_jointGrowthAnalyticUpper_reciprocal_scaled
  simp only [Function.comp_def] at ht
  have hbound : ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (1 / (jointGrowthBase ^ k * jointGrowthAnalyticUpper k)) ≤
        jointGrowthMeanMapCount k / ENNReal.ofReal (jointGrowthBase ^ k) := by
    filter_upwards [eventually_ge_atTop 4] with k hk
    have hb : 0 < jointGrowthBase ^ k := pow_pos (lt_trans (by norm_num) jointGrowthBase_gt_two) k
    have h := ENNReal.ofReal_le_ofReal (jointGrowthMeanMapCount_scaled_lower k hk)
    rw [ENNReal.ofReal_div_of_pos hb,
      ENNReal.ofReal_toReal (jointGrowthMeanMapCount_ne_top k (by omega))] at h
    exact h
  have h := liminf_le_liminf hbound
  rw [ht.liminf_eq] at h
  have he : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [he] at h

theorem jointGrowth_costCoefficient_ge_mean (C : ℕ → ℝ)
    (hC : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, meanOracleCost (uniformSource n) k ≤
      C k * meanCollisionTime (uniformSource n) k) (k : ℕ) (hk : 4 ≤ k) :
    (jointGrowthMeanMapCount k).toReal ≤ C k := by
  have hp : 0 < k := by omega
  have h := hC k (by omega) (jointGrowthPopulation k - 1)
  rw [meanOracleCost_wald _ hp, ← jointGrowthMeanMapCount_eq k hp,
    mul_comm (C k)] at h
  exact (mul_le_mul_iff_right₀ (meanCollisionTime_pos _ hp)).mp h

theorem jointGrowth_costCoefficient_eventual_lower (C : ℕ → ℝ)
    (hC : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, meanOracleCost (uniformSource n) k ≤
      C k * meanCollisionTime (uniformSource n) k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) - ε ≤ C k / jointGrowthBase ^ k := by
  filter_upwards [eventually_ge_atTop 4, jointGrowthMeanMapCount_eventual_lower ε hε]
    with k hk hmean
  exact hmean.trans (div_le_div_of_nonneg_right (jointGrowth_costCoefficient_ge_mean C hC k hk)
    (pow_nonneg (lt_trans (by norm_num) jointGrowthBase_gt_two).le k))

theorem jointGrowth_costCoefficient_liminf (C : ℕ → ℝ)
    (hC : ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, meanOracleCost (uniformSource n) k ≤
      C k * meanCollisionTime (uniformSource n) k) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun k : ℕ => ENNReal.ofReal (C k / jointGrowthBase ^ k)) atTop := by
  apply jointGrowthMeanMapCount_liminf.trans
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 4] with k hk
  have hb : 0 < jointGrowthBase ^ k := pow_pos (lt_trans (by norm_num) jointGrowthBase_gt_two) k
  have h := ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (jointGrowth_costCoefficient_ge_mean C hC k hk) hb.le)
  rw [ENNReal.ofReal_div_of_pos hb,
    ENNReal.ofReal_toReal (jointGrowthMeanMapCount_ne_top k (by omega))] at h
  exact h

/-- Each finite source lives on the same countably infinite ambient alphabet. -/
def uniformNatSource (n : ℕ) : PMF ℕ :=
  (uniformSource n).map (⟨Fin.val, Fin.val_injective⟩ : Fin (n + 1) ↪ ℕ)

theorem uniformNatSource_costs (n k : ℕ) (hk : 0 < k) :
    meanOracleCost (uniformNatSource n) k = meanOracleCost (uniformSource n) k ∧
      meanCollisionTime (uniformNatSource n) k = meanCollisionTime (uniformSource n) k := by
  constructor
  · rw [meanOracleCost, meanOracleCost, uniformNatSource, oracleCost_embed _ hk]
  · rw [meanCollisionTime, meanCollisionTime,
      ← meanBlockLength_eq_collisionTime _ hk, ← meanBlockLength_eq_collisionTime _ hk,
      uniformNatSource, meanBlockLength_embed _ hk]

theorem jointGrowth_natAmbient_costCoefficient_liminf (C : ℕ → ℝ)
    (hC : ∀ k : ℕ, 2 ≤ k → ∀ p : PMF ℕ, meanOracleCost p k ≤ C k * meanCollisionTime p k) :
    (1 / 2 : ℝ≥0∞) ≤ liminf (fun k : ℕ => ENNReal.ofReal (C k / jointGrowthBase ^ k)) atTop := by
  apply jointGrowth_costCoefficient_liminf C
  intro k hk n
  have h := hC k hk (uniformNatSource n)
  rw [(uniformNatSource_costs n k (by omega)).1,
    (uniformNatSource_costs n k (by omega)).2] at h
  exact h

end ProbabilityPowering

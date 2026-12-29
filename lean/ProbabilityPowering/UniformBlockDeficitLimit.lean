import ProbabilityPowering.UniformBlockLengthMoments

set_option autoImplicit false

/-! # Vanishing seen-set deficit at the general collision scale -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def uniformBlockDeficitRatio (n k : ℕ) (hk : 0 < k) : ℝ :=
  (∫ B, ((B.word.length : ℝ) - B.word.toFinset.card)
    ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / uniformPowerScale n k

theorem uniformBlockDeficitRatio_nonneg (n k : ℕ) (hk : 0 < k) :
    0 ≤ uniformBlockDeficitRatio n k hk := by
  apply div_nonneg _ (uniformPowerScale_pos n k).le
  apply integral_nonneg
  intro B
  exact sub_nonneg.mpr (Nat.cast_le.mpr B.word.toFinset_card_le)

theorem uniformBlockDeficitRatio_bound (n k : ℕ) (hk : 0 < k) :
    uniformBlockDeficitRatio n k hk ≤ uniformPowerMoment n k 2 / (2 * uniformPowerRoot n k) := by
  have h := uniform_blockDeficit_real_mean_le (α := Fin (n + 1)) k hk
  have hsq : (∫ B, (B.word.length : ℝ) * ((B.word.length : ℝ) - 1)
      ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) ≤
      ∫ B, (B.word.length : ℝ) ^ 2 ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure := by
    apply integral_mono (collisionBlock_factorial2_integrable _ k hk)
      (collisionBlock_length_pow_integrable _ k 2 hk)
    intro B
    have hb : 0 ≤ (B.word.length : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hs := uniformPowerScale_pos n k
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht : uniformBlockDeficitRatio n k hk ≤
      (∫ B, (B.word.length : ℝ) ^ 2 ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) /
        (2 * ((n : ℝ) + 1)) / uniformPowerScale n k := by
    apply div_le_div_of_nonneg_right _ hs.le
    apply h.trans
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      (div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) by positivity))
  rw [uniform_blockLength_moment] at ht
  convert ht using 1
  rw [uniformPowerScale_eq_div]
  have hr := (uniformPowerRoot_pos n k).ne'
  field_simp

theorem tendsto_uniformBlockDeficitRatio (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => uniformBlockDeficitRatio n k hk) atTop (𝓝 0) := by
  obtain ⟨C, _hC, hbound⟩ := uniformPowerMoment_uniform_bound k 2 hk
  have hu : Tendsto (fun n => C / (2 * uniformPowerRoot n k)) atTop (𝓝 0) := by
    convert tendsto_uniformPower_argument k hk (C / 2) using 1
    funext n
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    exact uniformBlockDeficitRatio_nonneg n k hk
  · intro n
    exact (uniformBlockDeficitRatio_bound n k hk).trans
      (div_le_div_of_nonneg_right (hbound n)
        (mul_nonneg (by norm_num) (uniformPowerRoot_pos n k).le))

end ProbabilityPowering

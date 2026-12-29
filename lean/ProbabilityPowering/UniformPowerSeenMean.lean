import ProbabilityPowering.UniformPowerSeenLimit

set_option autoImplicit false

/-! # Exact seen/exemption mean relations and the nonwinning mass scale -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem collisionBlock_exempt_integrable {α : Type*} [DecidableEq α] [Fintype α]
    (p : PMF α) (k : ℕ) (hk : 0 < k) :
    Integrable (fun B : CollisionBlock α k => (B.toCollisionMap.exempt.card : ℝ))
      (collisionBlockLaw p k hk).toMeasure := by
  apply (collisionBlock_seen_integrable p k hk).mono'
    (measurable_of_countable _).aestronglyMeasurable
  apply Eventually.of_forall
  intro B
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), B.seen_card_eq_exempt_add_one,
    Nat.cast_add, Nat.cast_one]
  linarith

theorem uniformPowerSeen_mean_ratio (n k : ℕ) (hk : 0 < k) :
    (∫ B, (B.word.toFinset.card : ℝ) ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) /
        uniformPowerScale n k = uniformPowerMoment n k 1 - uniformBlockDeficitRatio n k hk := by
  have hl := uniform_blockLength_moment n k 1 hk
  simp only [pow_one] at hl
  rw [uniformBlockDeficitRatio,
    integral_sub (collisionBlock_length_integrable _ k hk) (collisionBlock_seen_integrable _ k hk),
    sub_div, hl,
    mul_div_cancel_right₀ _ (uniformPowerScale_pos n k).ne']
  ring

theorem uniformPowerExempt_mean_ratio (n k : ℕ) (hk : 0 < k) :
    (∫ B, (B.toCollisionMap.exempt.card : ℝ)
      ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / uniformPowerScale n k =
      uniformPowerMoment n k 1 - uniformBlockDeficitRatio n k hk - 1 / uniformPowerScale n k := by
  have he (B : CollisionBlock (Fin (n + 1)) k) :
      (B.toCollisionMap.exempt.card : ℝ) = (B.word.toFinset.card : ℝ) - 1 := by
    rw [B.seen_card_eq_exempt_add_one, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [he]
  rw [integral_sub (collisionBlock_seen_integrable _ k hk) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_div, uniformPowerSeen_mean_ratio]

theorem tendsto_uniformPowerSeen_mean_ratio (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n =>
      (∫ B, (B.word.toFinset.card : ℝ)
        ∂(collisionBlockLaw (uniformSource n) k (by omega)).toMeasure) / uniformPowerScale n k)
      atTop (𝓝 ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)))) := by
  simp only [uniformPowerSeen_mean_ratio]
  simpa only [Nat.cast_one, sub_zero] using
    (tendsto_uniformPowerMoment k 1 hk (by decide)).sub (tendsto_uniformBlockDeficitRatio k (by omega))

theorem tendsto_uniformPowerExempt_mean_ratio (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n =>
      (∫ B, (B.toCollisionMap.exempt.card : ℝ)
        ∂(collisionBlockLaw (uniformSource n) k (by omega)).toMeasure) / uniformPowerScale n k)
      atTop (𝓝 ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)))) := by
  simp only [uniformPowerExempt_mean_ratio]
  simpa only [Nat.cast_one, sub_zero] using
    ((tendsto_uniformPowerMoment k 1 hk (by decide)).sub
      (tendsto_uniformBlockDeficitRatio k (by omega))).sub
        ((tendsto_uniformPowerScale k hk).const_div_atTop 1)

def uniformPowerExemptMass (n k : ℕ) (hk : 0 < k) : ℝ :=
  (∫ B, (B.toCollisionMap.exempt.card : ℝ)
    ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / ((n : ℝ) + 1)

theorem uniformPowerExemptMass_scale (n k : ℕ) (hk : 0 < k) :
    uniformPowerExemptMass n k hk * uniformPowerRoot n k =
      (∫ B, (B.toCollisionMap.exempt.card : ℝ)
        ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / uniformPowerScale n k := by
  rw [uniformPowerExemptMass, uniformPowerScale_eq_div, div_div_eq_mul_div]
  ring

theorem tendsto_uniformPowerExemptMass_scaled (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerExemptMass n k (by omega) * uniformPowerRoot n k)
      atTop (𝓝 ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)))) := by
  simpa only [uniformPowerExemptMass_scale] using tendsto_uniformPowerExempt_mean_ratio k hk

theorem tendsto_uniformPowerExemptMass (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerExemptMass n k (by omega)) atTop (𝓝 0) := by
  have h := (tendsto_uniformPowerExemptMass_scaled k hk).mul
    (tendsto_uniformPower_argument k (by omega) 1)
  have he (n : ℕ) : uniformPowerExemptMass n k (by omega) * uniformPowerRoot n k *
      (1 / uniformPowerRoot n k) = uniformPowerExemptMass n k (by omega) := by
    field_simp [(uniformPowerRoot_pos n k).ne']
  simpa only [he, mul_zero] using h

end ProbabilityPowering

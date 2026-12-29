import ProbabilityPowering.UniformBlockDeficit

set_option autoImplicit false

/-! # Length moments on the actual finite-source collision-block law -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem collisionBlock_length_pow_integrable (p : PMF α) (k r : ℕ) (hk : 0 < k) :
    Integrable (fun B : CollisionBlock α k => (B.word.length : ℝ) ^ r)
      (collisionBlockLaw p k hk).toMeasure := by
  apply (integrable_const (((Fintype.card α * (k - 1) + 1 : ℕ) : ℝ) ^ r)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  apply Eventually.of_forall
  intro B
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast B.word_length_finite_bound) r

theorem collisionBlock_length_integrable (p : PMF α) (k : ℕ) (hk : 0 < k) :
    Integrable (fun B : CollisionBlock α k => (B.word.length : ℝ))
      (collisionBlockLaw p k hk).toMeasure := by
  simpa only [pow_one] using collisionBlock_length_pow_integrable p k 1 hk

theorem collisionBlock_factorial2_integrable (p : PMF α) (k : ℕ) (hk : 0 < k) :
    Integrable (fun B : CollisionBlock α k => (B.word.length : ℝ) * ((B.word.length : ℝ) - 1))
      (collisionBlockLaw p k hk).toMeasure := by
  convert (collisionBlock_length_pow_integrable p k 2 hk).sub
    (collisionBlock_length_integrable p k hk) using 1
  ext B
  change (B.word.length : ℝ) * ((B.word.length : ℝ) - 1) =
    (B.word.length : ℝ) ^ 2 - B.word.length
  ring

theorem uniform_blockLength_integral (n k : ℕ) (hk : 0 < k) (f : ℝ → ℝ) :
    (∫ B, f ((B.word.length : ℝ) / uniformPowerScale n k)
      ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) =
      ∫ ω, f (uniformPowerIndex n k ω) ∂iidStream (uniformSource n) := by
  rw [← readCollisionBlock_law (uniformSource n) hk,
    integral_map (measurable_readCollisionBlock hk).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [iidStream_ae_collisionBlock (uniformSource n) hk] with ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock k hk ω) ω
    (readCollisionBlock_mem_prefix hk ω hω)
  unfold uniformPowerIndex
  rw [ht]
  rfl

theorem uniform_blockLength_moment (n k r : ℕ) (hk : 0 < k) :
    (∫ B, (B.word.length : ℝ) ^ r ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) =
      uniformPowerMoment n k r * uniformPowerScale n k ^ r := by
  have h := uniform_blockLength_integral n k hk (fun x => x ^ r)
  simp only [div_pow, integral_div] at h
  exact (div_eq_iff (pow_ne_zero _ (uniformPowerScale_pos n k).ne')).mp h

end ProbabilityPowering

import ProbabilityPowering.SetIntersection

set_option autoImplicit false

/-! # The support-independent bound on intersections of collision-block seen sets -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Intersection of the seen sets of the first n+1 completed collision blocks. -/
def blockSeenIntersection (σ : ℕ → CollisionBlock α k) (n : ℕ) : Finset α :=
  iidSetIntersection (fun B => B.word.toFinset) σ n

theorem mem_blockSeenIntersection (σ : ℕ → CollisionBlock α k) (n : ℕ) (a : α) :
    a ∈ blockSeenIntersection σ n ↔ ∀ i ∈ Finset.range (n + 1), a ∈ (σ i).word := by
  simp only [blockSeenIntersection, mem_iidSetIntersection, List.mem_toFinset]

variable [Countable α]

theorem measurable_blockSeenIntersection_card (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => ((blockSeenIntersection σ n).card : ℝ≥0∞)) :=
  measurable_finset_card _ (fun a => measurableSet_iidSetIntersection _ n a)

theorem blockSeenIntersection_mean (p : PMF α) (hk : 0 < k) (n : ℕ) :
    (∫⁻ σ, ((blockSeenIntersection σ n).card : ℝ≥0∞) ∂iidStream (collisionBlockLaw p k hk)) =
      ∑' a, ((collisionBlockLaw p k hk).toMeasure {B | a ∈ B.word}) ^ (n + 1) := by
  simpa only [blockSeenIntersection, List.mem_toFinset] using
    iidSetIntersection_mean (collisionBlockLaw p k hk) (fun B => B.word.toFinset) n

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem blockSeenIntersection_mean_le (p : PMF α) (hk : 0 < k) (n : ℕ) :
    (∫⁻ σ, ((blockSeenIntersection σ n).card : ℝ≥0∞) ∂iidStream (collisionBlockLaw p k hk)) ≤
      meanBlockLength p k hk ^ (n + 1) * powerSum p (n + 1) := by
  rw [blockSeenIntersection_mean]
  calc
    (∑' a, ((collisionBlockLaw p k hk).toMeasure {B | a ∈ B.word}) ^ (n + 1)) ≤
        ∑' a, (p a * meanBlockLength p k hk) ^ (n + 1) := by
      apply ENNReal.tsum_le_tsum
      intro a
      exact ENNReal.pow_le_pow_left (block_seen_probability_le p hk a)
    _ = powerSum p (n + 1) * meanBlockLength p k hk ^ (n + 1) := by
      simp only [powerSum, mul_pow, ENNReal.tsum_mul_right]
    _ = _ := mul_comm _ _

theorem meanBlockLength_mul_scale_le (p : PMF α) (hk : 0 < k) :
    meanBlockLength p k hk * ENNReal.ofReal (collisionScale p k) ≤ (k : ℝ≥0∞) := by
  have ha := collisionScale_pos p hk
  calc
    meanBlockLength p k hk * ENNReal.ofReal (collisionScale p k) ≤
        ENNReal.ofReal ((k : ℝ) / collisionScale p k) * ENNReal.ofReal (collisionScale p k) :=
      mul_le_mul_left (meanBlockLength_bounds p hk).2 _
    _ = ENNReal.ofReal (k : ℝ) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg k) ha.le), div_mul_cancel₀ _ ha.ne']
    _ = _ := by simp

omit [DecidableEq α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem ofReal_collisionScale_pow (p : PMF α) (hk : 0 < k) :
    ENNReal.ofReal (collisionScale p k) ^ k = powerSum p k := by
  rw [← ENNReal.ofReal_pow (collisionScale_pos p hk).le k, collisionScale_pow p hk,
    realPowerSum, ENNReal.ofReal_toReal (powerSum_ne_top p hk)]

theorem meanBlockLength_power_sum_le (p : PMF α) (hk : 0 < k) :
    meanBlockLength p k hk ^ k * powerSum p k ≤ (k : ℝ≥0∞) ^ k := by
  rw [← ofReal_collisionScale_pow p hk, ← mul_pow]
  exact ENNReal.pow_le_pow_left (meanBlockLength_mul_scale_le p hk)

theorem blockSeenIntersection_collision_mean_le (p : PMF α) (hk : 0 < k) :
    (∫⁻ σ, ((blockSeenIntersection σ (k - 1)).card : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k hk)) ≤ (k : ℝ≥0∞) ^ k := by
  have h := blockSeenIntersection_mean_le p hk (k - 1)
  have he : k - 1 + 1 = k := by omega
  rw [he] at h
  exact h.trans (meanBlockLength_power_sum_le p hk)

end ProbabilityPowering

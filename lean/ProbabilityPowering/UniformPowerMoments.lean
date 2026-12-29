import ProbabilityPowering.CollisionMomentUpper
import ProbabilityPowering.UniformPowerClockMoments

set_option autoImplicit false

/-! # Uniform bounds for the actual discrete collision-count moments -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem uniformPowerIndex_nonneg (n k : ℕ) (ω : ℕ → Fin (n + 1)) :
    0 ≤ uniformPowerIndex n k ω :=
  div_nonneg ENNReal.toReal_nonneg (uniformPowerScale_pos n k).le

theorem uniformPowerIndex_lintegral_pow_le_clock (n k r : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (uniformPowerIndex n k ω ^ r) ∂iidStream (uniformSource n)) ≤
      ∫⁻ z, ENNReal.ofReal (uniformPowerClock n k z ^ r) ∂clockedOracleLaw (uniformSource n) := by
  unfold uniformPowerIndex uniformPowerClock
  rw [lintegral_ofReal_div_pow _ _ _ (uniformPowerScale_pos n k),
    lintegral_ofReal_div_pow _ _ _ (uniformPowerScale_pos n k)]
  exact mul_le_mul_left (collisionIndex_lintegral_pow_le_clock (uniformSource n) k r) _

theorem integrable_uniformPowerIndex_pow (n k r : ℕ) (hk : 0 < k) :
    Integrable (fun ω => uniformPowerIndex n k ω ^ r) (iidStream (uniformSource n)) := by
  cases r with
  | zero => simpa only [pow_zero] using integrable_const (1 : ℝ)
  | succ r =>
    have hm : Measurable (fun ω => ENNReal.ofReal (uniformPowerIndex n k ω ^ (r + 1))) :=
      ENNReal.measurable_ofReal.comp ((measurable_uniformPowerIndex n k).pow_const _)
    have hf : (∫⁻ ω, ENNReal.ofReal (uniformPowerIndex n k ω ^ (r + 1))
        ∂iidStream (uniformSource n)) ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ (uniformPowerIndex_lintegral_pow_le_clock n k (r + 1))
      rw [uniformPowerClock_lintegral_pow n k r hk]
      exact ENNReal.ofReal_ne_top
    have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
    simpa only [ENNReal.toReal_ofReal (pow_nonneg (uniformPowerIndex_nonneg n k _) (r + 1))] using hi

theorem uniformPowerIndex_integral_pow_le_clock (n k r : ℕ) (hk : 0 < k) :
    (∫ ω, uniformPowerIndex n k ω ^ (r + 1) ∂iidStream (uniformSource n)) ≤
      ∫ z, uniformPowerClock n k z ^ (r + 1) ∂clockedOracleLaw (uniformSource n) := by
  have h := uniformPowerIndex_lintegral_pow_le_clock n k (r + 1)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_uniformPowerIndex_pow n k (r + 1) hk)
    (Eventually.of_forall (fun ω => pow_nonneg (uniformPowerIndex_nonneg n k ω) _)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_uniformPowerClock_pow n k r hk)
    (Eventually.of_forall (fun z => pow_nonneg (uniformPowerClock_nonneg n k z) _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg (fun z => pow_nonneg (uniformPowerClock_nonneg n k z) _))).mp h

theorem uniformPowerIndex_moment_bound (n k r : ℕ) (hk : 0 < k) :
    (∫ ω, uniformPowerIndex n k ω ^ (r + 1) ∂iidStream (uniformSource n)) ≤
      ((r : ℝ) + 1) * ∑ j ∈ Finset.range k, ((r + j).factorial : ℝ) / (j.factorial : ℝ) :=
  (uniformPowerIndex_integral_pow_le_clock n k r hk).trans (uniformPowerClock_moment_bound n k r hk)

def uniformPowerMoment (n k r : ℕ) : ℝ :=
  ∫ ω, uniformPowerIndex n k ω ^ r ∂iidStream (uniformSource n)

theorem uniformPowerMoment_nonneg (n k r : ℕ) : 0 ≤ uniformPowerMoment n k r :=
  integral_nonneg (fun ω => pow_nonneg (uniformPowerIndex_nonneg n k ω) r)

@[simp] theorem uniformPowerMoment_zero (n k : ℕ) : uniformPowerMoment n k 0 = 1 := by
  simp [uniformPowerMoment]

theorem uniformPowerMoment_uniform_bound (k r : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, uniformPowerMoment n k r ≤ C := by
  cases r with
  | zero => exact ⟨1, by norm_num, by simp⟩
  | succ r =>
    refine ⟨((r : ℝ) + 1) * ∑ j ∈ Finset.range k,
      ((r + j).factorial : ℝ) / (j.factorial : ℝ), ?_, fun n => uniformPowerIndex_moment_bound n k r hk⟩
    positivity

end ProbabilityPowering

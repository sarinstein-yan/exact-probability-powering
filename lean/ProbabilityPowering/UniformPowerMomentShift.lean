import ProbabilityPowering.UniformPowerMoments

set_option autoImplicit false

/-! # Conditional Gamma upper bound as a vanishing finite moment correction -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem integrable_uniformPowerIndex_add_pow (n k r : ℕ) (hk : 0 < k) (c : ℝ) :
    Integrable (fun ω => (uniformPowerIndex n k ω + c) ^ r) (iidStream (uniformSource n)) := by
  simp_rw [add_pow]
  exact integrable_finset_sum _ (fun j _ =>
    ((integrable_uniformPowerIndex_pow n k j hk).mul_const _).mul_const _)

theorem uniformPowerIndex_integral_add_pow (n k r : ℕ) (hk : 0 < k) (c : ℝ) :
    (∫ ω, (uniformPowerIndex n k ω + c) ^ r ∂iidStream (uniformSource n)) =
      uniformPowerMoment n k r + ∑ j ∈ Finset.range r,
        uniformPowerMoment n k j * c ^ (r - j) * (r.choose j : ℝ) := by
  simp_rw [add_pow]
  rw [integral_finset_sum _ (fun j _ =>
    ((integrable_uniformPowerIndex_pow n k j hk).mul_const _).mul_const _)]
  simp_rw [integral_mul_const]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
    uniformPowerMoment]
  rw [add_comm]

def uniformPowerMomentCorrection (n k r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, uniformPowerMoment n k j *
    ((r : ℝ) / uniformPowerScale n k) ^ (r - j) * (r.choose j : ℝ)

theorem uniformPowerMomentCorrection_nonneg (n k r : ℕ) :
    0 ≤ uniformPowerMomentCorrection n k r := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (uniformPowerMoment_nonneg n k j)
    (pow_nonneg (div_nonneg (Nat.cast_nonneg r) (uniformPowerScale_pos n k).le) _)) (Nat.cast_nonneg _)

theorem uniformPowerClock_lintegral_pow_le_index_shift (n k r : ℕ) :
    (∫⁻ z, ENNReal.ofReal (uniformPowerClock n k z ^ r) ∂clockedOracleLaw (uniformSource n)) ≤
      ∫⁻ ω, ENNReal.ofReal ((uniformPowerIndex n k ω +
        (r : ℝ) / uniformPowerScale n k) ^ r) ∂iidStream (uniformSource n) := by
  unfold uniformPowerClock uniformPowerIndex
  simp_rw [← add_div]
  rw [lintegral_ofReal_div_pow _ _ _ (uniformPowerScale_pos n k),
    lintegral_ofReal_div_pow _ _ _ (uniformPowerScale_pos n k)]
  exact mul_le_mul_left (collisionClock_lintegral_pow_le_shift (uniformSource n) k r) _

theorem uniformPowerClock_integral_pow_le_index_correction (n k r : ℕ) (hk : 0 < k) :
    (∫ z, uniformPowerClock n k z ^ (r + 1) ∂clockedOracleLaw (uniformSource n)) ≤
      uniformPowerMoment n k (r + 1) + uniformPowerMomentCorrection n k (r + 1) := by
  have h := uniformPowerClock_lintegral_pow_le_index_shift n k (r + 1)
  have hs (ω : ℕ → Fin (n + 1)) : 0 ≤ (uniformPowerIndex n k ω +
      ((r + 1 : ℕ) : ℝ) / uniformPowerScale n k) ^ (r + 1) := by
    apply pow_nonneg
    exact add_nonneg (uniformPowerIndex_nonneg n k ω)
      (div_nonneg (Nat.cast_nonneg _) (uniformPowerScale_pos n k).le)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_uniformPowerClock_pow n k r hk)
    (Eventually.of_forall (fun z => pow_nonneg (uniformPowerClock_nonneg n k z) _)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_uniformPowerIndex_add_pow n k (r + 1) hk _)
    (Eventually.of_forall hs)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hs)).mp h
  rw [uniformPowerIndex_integral_add_pow n k (r + 1) hk] at hreal
  exact hreal

theorem tendsto_uniformPowerMomentCorrection (k r : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMomentCorrection n k r) atTop (𝓝 0) := by
  have ht (j : ℕ) (hj : j ∈ Finset.range r) :
      Tendsto (fun n => uniformPowerMoment n k j *
        ((r : ℝ) / uniformPowerScale n k) ^ (r - j) * (r.choose j : ℝ)) atTop (𝓝 0) := by
    have hrj : r - j ≠ 0 := by have h := Finset.mem_range.mp hj; omega
    obtain ⟨C, hC, hbound⟩ := uniformPowerMoment_uniform_bound k j (by omega)
    have hp : Tendsto (fun n => ((r : ℝ) / uniformPowerScale n k) ^ (r - j)) atTop (𝓝 0) := by
      simpa only [zero_pow hrj] using ((tendsto_uniformPowerScale k hk).const_div_atTop (r : ℝ)).pow (r - j)
    have hlim : Tendsto (fun n => C * ((r : ℝ) / uniformPowerScale n k) ^ (r - j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp.const_mul C
    have hm : Tendsto (fun n => uniformPowerMoment n k j *
        ((r : ℝ) / uniformPowerScale n k) ^ (r - j)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      · intro n
        exact mul_nonneg (uniformPowerMoment_nonneg n k j)
          (pow_nonneg (div_nonneg (Nat.cast_nonneg r) (uniformPowerScale_pos n k).le) _)
      · intro n
        exact mul_le_mul_of_nonneg_right (hbound n)
          (pow_nonneg (div_nonneg (Nat.cast_nonneg r) (uniformPowerScale_pos n k).le) _)
    simpa only [zero_mul] using hm.mul_const (r.choose j : ℝ)
  have h := tendsto_finset_sum (Finset.range r) ht
  simpa only [Finset.sum_const_zero, uniformPowerMomentCorrection] using h

end ProbabilityPowering

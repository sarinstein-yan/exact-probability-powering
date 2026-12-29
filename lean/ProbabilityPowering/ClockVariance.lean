import ProbabilityPowering.ErlangMoments
import ProbabilityPowering.CollisionExpectation
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false

/-! # Exact square fluctuation between actual collision clocks and oracle draws -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem erlangMeasure_integral_id (n : ℕ) :
    (∫ x : ℝ, x ∂erlangMeasure n) = (n : ℝ) + 1 := by
  have h := erlangMeasure_integral_pow n 1
  simp only [pow_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [h]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem erlangMeasure_integral_sq (n : ℕ) :
    (∫ x : ℝ, x ^ 2 ∂erlangMeasure n) = ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  rw [erlangMeasure_integral_pow]
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem integrable_erlangMeasure_centered_sq (n : ℕ) :
    Integrable (fun x : ℝ => (x - ((n : ℝ) + 1)) ^ 2) (erlangMeasure n) := by
  have h₁ : Integrable (fun x : ℝ => x) (erlangMeasure n) := by
    simpa only [pow_one] using integrable_erlangMeasure_pow n 1
  have h₂ := integrable_erlangMeasure_pow n 2
  have h := (h₂.sub (h₁.const_mul (2 * ((n : ℝ) + 1)))).add
    (integrable_const (((n : ℝ) + 1) ^ 2))
  convert h using 1
  funext x
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem erlangMeasure_integral_centered_sq (n : ℕ) :
    (∫ x : ℝ, (x - ((n : ℝ) + 1)) ^ 2 ∂erlangMeasure n) = (n : ℝ) + 1 := by
  have h₁ : Integrable (fun x : ℝ => x) (erlangMeasure n) := by
    simpa only [pow_one] using integrable_erlangMeasure_pow n 1
  have h₂ := integrable_erlangMeasure_pow n 2
  have hsub : Integrable (fun x : ℝ => x ^ 2 - (2 * ((n : ℝ) + 1)) * x)
      (erlangMeasure n) := h₂.sub (h₁.const_mul _)
  have he : (fun x : ℝ => (x - ((n : ℝ) + 1)) ^ 2) =
      (fun x => x ^ 2 - (2 * ((n : ℝ) + 1)) * x + ((n : ℝ) + 1) ^ 2) := by
    funext x
    ring
  rw [he, integral_add hsub (integrable_const _),
    integral_sub h₂ (h₁.const_mul _), integral_const_mul,
    erlangMeasure_integral_sq, erlangMeasure_integral_id, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

theorem erlangMeasure_lintegral_centered_sq (n : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((x - ((n : ℝ) + 1)) ^ 2) ∂erlangMeasure n) =
      (n + 1 : ℝ≥0∞) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_erlangMeasure_centered_sq n)
    (Eventually.of_forall (fun _ => sq_nonneg _)), erlangMeasure_integral_centered_sq]
  rw [ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_one]

theorem clockPrefix_lintegral_centered_sq (n : ℕ) :
    (∫⁻ ξ, ENNReal.ofReal ((clockPrefix ξ n - (n : ℝ)) ^ 2) ∂exponentialClocks) = n := by
  cases n with
  | zero => simp
  | succ n =>
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal ((x - ((n : ℝ) + 1)) ^ 2)) := by
      fun_prop
    simpa only [Nat.cast_add, Nat.cast_one] using
      (calc
        (∫⁻ ξ, ENNReal.ofReal ((clockPrefix ξ (n + 1) - ((n : ℝ) + 1)) ^ 2)
          ∂exponentialClocks) =
            ∫⁻ x : ℝ, ENNReal.ofReal ((x - ((n : ℝ) + 1)) ^ 2) ∂erlangMeasure n := by
              rw [← clockPrefix_erlang_law n,
                lintegral_map hm (measurable_clockPrefix (n + 1))]
        _ = (n + 1 : ℝ≥0∞) := erlangMeasure_lintegral_centered_sq n)

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

def collisionClockError (k : ℕ) (z : (ℕ → α) × (ℕ → ℝ)) : ℝ :=
  (clockedCollisionTime k z).toReal - (ENat.toENNReal (collisionTime k z.1)).toReal

theorem measurable_collisionClockError (k : ℕ) :
    Measurable (collisionClockError (α := α) k) :=
  (measurable_clockedCollisionTime k).ennreal_toReal.sub
    (((measurable_stoppingTimeENNReal (collisionTime_isStoppingTime k)).comp measurable_fst).ennreal_toReal)

/-- Conditioning on the labels leaves a fixed number of independent clock intervals. -/
theorem collisionClockError_lintegral_sq (p : PMF α) (k : ℕ) :
    (∫⁻ z, ENNReal.ofReal (collisionClockError k z ^ 2) ∂clockedOracleLaw p) =
      ∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      ENNReal.ofReal (collisionClockError k z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_collisionClockError k).pow_const 2)
  rw [clockedOracleLaw, lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [iidStream_ae_collisionTime_finite p k] with ω hω
  cases hn : collisionTime k ω with
  | top => exact False.elim (hω hn)
  | coe n =>
    calc
      (∫⁻ ξ, ENNReal.ofReal (collisionClockError k (ω, ξ) ^ 2) ∂exponentialClocks) =
          ∫⁻ ξ, ENNReal.ofReal ((clockPrefix ξ n - (n : ℝ)) ^ 2) ∂exponentialClocks := by
        apply lintegral_congr_ae
        filter_upwards [exponentialClocks_ae_pos] with ξ hξ
        have hnonneg : ∀ r, 0 ≤ ξ r := fun r => (hξ r).le
        have hprefix := clockedTime_of_eq_prefix (collisionTime k) (ω, ξ) n hn hnonneg
        change ENNReal.ofReal (((clockedTime (collisionTime k) (ω, ξ)).toReal -
          (ENat.toENNReal (collisionTime k ω)).toReal) ^ 2) = _
        rw [hprefix, ENNReal.toReal_ofReal (clockPrefix_nonneg hnonneg n), hn]
        change ENNReal.ofReal ((clockPrefix ξ n - (n : ℝ≥0∞).toReal) ^ 2) = _
        rw [ENNReal.toReal_natCast]
      _ = (n : ℝ≥0∞) := clockPrefix_lintegral_centered_sq n
      _ = ENat.toENNReal (collisionTime k ω) := by rw [hn]; rfl
    all_goals rw [hn]

theorem collisionClockError_integral_sq (p : PMF α) (k : ℕ) :
    (∫ z, collisionClockError k z ^ 2 ∂clockedOracleLaw p) = meanCollisionTime p k := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      ENNReal.ofReal (collisionClockError k z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_collisionClockError k).pow_const 2)
  have h := integral_toReal (μ := clockedOracleLaw p) hm.aemeasurable
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), collisionClockError_lintegral_sq] at h
  exact h

theorem collisionClockError_tail (p : PMF α) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    clockedOracleLaw p {z | ε ≤ |collisionClockError k z|} ≤
      ENNReal.ofReal (meanCollisionTime p k / ε ^ 2) := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      ENNReal.ofReal (collisionClockError k z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_collisionClockError k).pow_const 2)
  have he : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h := meas_ge_le_lintegral_div (μ := clockedOracleLaw p) hm.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr he)
    ENNReal.ofReal_ne_top
  calc
    clockedOracleLaw p {z | ε ≤ |collisionClockError k z|} ≤
        clockedOracleLaw p {z | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (collisionClockError k z ^ 2)} := by
      apply measure_mono
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hs := pow_le_pow_left₀ hε.le hz 2
      simpa only [sq_abs] using hs
    _ ≤ _ := h
    _ = _ := by
      rw [collisionClockError_lintegral_sq, ENNReal.ofReal_div_of_pos he,
        meanCollisionTime, ENNReal.ofReal_toReal (collisionTime_mean_ne_top p hk)]

end ProbabilityPowering

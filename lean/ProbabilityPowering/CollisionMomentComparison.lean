import ProbabilityPowering.ClockVariance

set_option autoImplicit false

/-! # Draw-count moments are bounded by moments of the independent clock

Conditioning on the labels fixes the number of exponential gaps. The Gamma
moment factorial ratio dominates that count raised to every natural power.
No independence between the stopping count and labels is assumed.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem clockPrefix_lintegral_pow (n r : ℕ) :
    (∫⁻ ξ, ENNReal.ofReal (clockPrefix ξ (n + 1) ^ r) ∂exponentialClocks) =
      ENNReal.ofReal (((n + r).factorial : ℝ) / (n.factorial : ℝ)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ r)) := by fun_prop
  rw [← erlangMeasure_lintegral_pow n r, ← clockPrefix_erlang_law n,
    lintegral_map hm (measurable_clockPrefix (n + 1))]

theorem clockPrefix_lintegral_pow_ge (n r : ℕ) :
    ENNReal.ofReal ((n : ℝ) ^ r) ≤
      ∫⁻ ξ, ENNReal.ofReal (clockPrefix ξ n ^ r) ∂exponentialClocks := by
  cases n with
  | zero => simp [clockPrefix]
  | succ n =>
    rw [clockPrefix_lintegral_pow]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (show (0 : ℝ) < n.factorial by positivity)).mpr
    have h := Nat.factorial_mul_pow_le_factorial (m := n) (n := r)
    exact_mod_cast (by simpa only [Nat.mul_comm] using h)

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem collisionIndex_lintegral_pow_le_clock (p : PMF α) (k r : ℕ) :
    (∫⁻ ω, ENNReal.ofReal ((ENat.toENNReal (collisionTime k ω)).toReal ^ r) ∂iidStream p) ≤
      ∫⁻ z, ENNReal.ofReal ((clockedCollisionTime k z).toReal ^ r) ∂clockedOracleLaw p := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      ENNReal.ofReal ((clockedCollisionTime k z).toReal ^ r)) :=
    ENNReal.measurable_ofReal.comp ((measurable_clockedCollisionTime k).ennreal_toReal.pow_const r)
  rw [clockedOracleLaw, lintegral_prod _ hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [iidStream_ae_collisionTime_finite p k] with ω hω
  cases hn : collisionTime k ω with
  | top => exact False.elim (hω hn)
  | coe n =>
    change ENNReal.ofReal ((n : ℝ≥0∞).toReal ^ r) ≤ _
    rw [ENNReal.toReal_natCast]
    apply (clockPrefix_lintegral_pow_ge n r).trans_eq
    apply lintegral_congr_ae
    filter_upwards [exponentialClocks_ae_pos] with ξ hξ
    have hnonneg : ∀ j, 0 ≤ ξ j := fun j => (hξ j).le
    have hprefix := clockedTime_of_eq_prefix (collisionTime k) (ω, ξ) n hn hnonneg
    change ENNReal.ofReal (clockPrefix ξ n ^ r) =
      ENNReal.ofReal ((clockedTime (collisionTime k) (ω, ξ)).toReal ^ r)
    rw [hprefix, ENNReal.toReal_ofReal (clockPrefix_nonneg hnonneg n)]

end ProbabilityPowering

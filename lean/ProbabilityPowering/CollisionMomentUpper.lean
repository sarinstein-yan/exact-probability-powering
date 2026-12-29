import ProbabilityPowering.CollisionMomentComparison

set_option autoImplicit false

/-! # Upper conditional clock moments and deterministic rescaling -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem clockPrefix_lintegral_pow_le (n r : ℕ) :
    (∫⁻ ξ, ENNReal.ofReal (clockPrefix ξ n ^ r) ∂exponentialClocks) ≤
      ENNReal.ofReal (((n : ℝ) + r) ^ r) := by
  cases n with
  | zero =>
    simp only [clockPrefix, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add,
      lintegral_const, measure_univ, mul_one]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg r) r
  | succ n =>
    rw [clockPrefix_lintegral_pow]
    apply ENNReal.ofReal_le_ofReal
    have he : ((n + r).factorial : ℝ) / (n.factorial : ℝ) =
        ((n + 1).ascFactorial r : ℝ) := by
      apply (div_eq_iff (by positivity : (n.factorial : ℝ) ≠ 0)).mpr
      exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.factorial_mul_ascFactorial n r).symm)
    rw [he]
    have h := (Nat.ascFactorial_le_pow_add n r).trans
      (Nat.pow_le_pow_left (show n + r ≤ n + 1 + r by omega) r)
    exact_mod_cast h

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem collisionClock_lintegral_pow_le_shift (p : PMF α) (k r : ℕ) :
    (∫⁻ z, ENNReal.ofReal ((clockedCollisionTime k z).toReal ^ r) ∂clockedOracleLaw p) ≤
      ∫⁻ ω, ENNReal.ofReal (((ENat.toENNReal (collisionTime k ω)).toReal + r) ^ r) ∂iidStream p := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      ENNReal.ofReal ((clockedCollisionTime k z).toReal ^ r)) :=
    ENNReal.measurable_ofReal.comp ((measurable_clockedCollisionTime k).ennreal_toReal.pow_const r)
  rw [clockedOracleLaw, lintegral_prod _ hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [iidStream_ae_collisionTime_finite p k] with ω hω
  cases hn : collisionTime k ω with
  | top => exact False.elim (hω hn)
  | coe n =>
    change _ ≤ ENNReal.ofReal (((n : ℝ≥0∞).toReal + r) ^ r)
    rw [ENNReal.toReal_natCast]
    apply le_trans _ (clockPrefix_lintegral_pow_le n r)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [exponentialClocks_ae_pos] with ξ hξ
    have hnonneg : ∀ j, 0 ≤ ξ j := fun j => (hξ j).le
    have hprefix := clockedTime_of_eq_prefix (collisionTime k) (ω, ξ) n hn hnonneg
    change ENNReal.ofReal ((clockedTime (collisionTime k) (ω, ξ)).toReal ^ r) =
      ENNReal.ofReal (clockPrefix ξ n ^ r)
    rw [hprefix, ENNReal.toReal_ofReal (clockPrefix_nonneg hnonneg n)]

theorem lintegral_ofReal_div_pow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (r : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ ω, ENNReal.ofReal ((f ω / a) ^ r) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂μ) * (ENNReal.ofReal (a ^ r))⁻¹ := by
  simp_rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos ha r), div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha r)))

end ProbabilityPowering

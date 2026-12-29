import ProbabilityPowering.PoissonMarking
import Mathlib.MeasureTheory.Integral.Layercake

set_option autoImplicit false

/-!
# Two-sided bounds for the original oracle collision expectation

The proved marked-clock survival law, layer-cake formula and mean-one clock
identity transfer the analytic Gamma bounds to the original inclusive count
of oracle calls. Finiteness is a conclusion of the upper bound.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem collisionTime_mean_eq_poisson_integral (p : PMF α) (k : ℕ) :
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) =
      ∫⁻ t : ℝ in Ioi 0, poissonCountsLaw (sourceRates p) t.toNNReal (poissonNoCollision k) := by
  calc
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) =
        ∫⁻ z, clockedCollisionTime k z ∂clockedOracleLaw p := (clockedCollisionTime_mean p k).symm
    _ = ∫⁻ z, ENNReal.ofReal (clockedCollisionTime k z).toReal ∂clockedOracleLaw p := by
      apply lintegral_congr_ae
      filter_upwards [clockedCollisionTime_ae_finite p k] with z hz
      exact (ENNReal.ofReal_toReal hz).symm
    _ = ∫⁻ t : ℝ in Ioi 0, clockedOracleLaw p {z | t < (clockedCollisionTime k z).toReal} :=
      lintegral_eq_lintegral_meas_lt (clockedOracleLaw p)
        (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
        (measurable_clockedCollisionTime k).ennreal_toReal.aemeasurable
    _ = ∫⁻ t : ℝ in Ioi 0,
        clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      apply measure_congr
      apply eventuallyEq_set.mpr
      filter_upwards [clockedCollisionTime_ae_finite p k] with z hz
      exact (ENNReal.ofReal_lt_iff_lt_toReal ht'.le hz).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simpa only [Real.coe_toNNReal t ht'.le] using
        clockedCollision_survival_poissonCounts p k t.toNNReal

theorem collisionTime_mean_bounds (p : PMF α) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) *
      Real.Gamma (1 + 1 / (k : ℝ)) / collisionScale p k) ≤
        (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ∧
      (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≤
        ENNReal.ofReal ((k : ℝ) / collisionScale p k) := by
  rw [collisionTime_mean_eq_poisson_integral]
  exact source_poissonCounts_integral_bounds p hk

theorem collisionTime_mean_ne_top (p : PMF α) {k : ℕ} (hk : 0 < k) :
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (collisionTime_mean_bounds p hk).2

theorem collisionTime_real_integrable (p : PMF α) {k : ℕ} (hk : 0 < k) :
    Integrable (fun ω => (ENat.toENNReal (collisionTime k ω)).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal (collisionTime_isStoppingTime k)).aemeasurable
    (collisionTime_mean_ne_top p hk)

def meanCollisionTime (p : PMF α) (k : ℕ) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p).toReal

theorem meanCollisionTime_eq_integral (p : PMF α) (k : ℕ) :
    meanCollisionTime p k = ∫ ω, (ENat.toENNReal (collisionTime k ω)).toReal ∂iidStream p := by
  symm
  apply integral_toReal
  · exact (measurable_stoppingTimeENNReal (collisionTime_isStoppingTime k)).aemeasurable
  · filter_upwards [iidStream_ae_collisionTime_finite p k] with ω hω
    cases ht : collisionTime k ω with
    | top => exact False.elim (hω ht)
    | coe n =>
      change (n : ℝ≥0∞) < ⊤
      simp

theorem meanCollisionTime_bounds (p : PMF α) {k : ℕ} (hk : 0 < k) :
    (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) /
        collisionScale p k ≤ meanCollisionTime p k ∧
      meanCollisionTime p k ≤ (k : ℝ) / collisionScale p k := by
  obtain ⟨hl, hu⟩ := collisionTime_mean_bounds p hk
  constructor
  · exact (ENNReal.ofReal_le_iff_le_toReal (collisionTime_mean_ne_top p hk)).mp hl
  · exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (Nat.cast_nonneg k) (collisionScale_pos p hk).le) hu

end ProbabilityPowering

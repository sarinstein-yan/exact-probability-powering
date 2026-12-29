import ProbabilityPowering.PowerLaw
import ProbabilityPowering.PoissonIntegrals

set_option autoImplicit false

/-! # The collision scale for an arbitrary source PMF -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal NNReal

variable {α : Type*}

def collisionScale (p : PMF α) (k : ℕ) : ℝ := realPowerSum p k ^ (1 / (k : ℝ))

def sourceRates (p : PMF α) (i : α) : ℝ≥0 := ⟨mass p i, mass_nonneg p i⟩

theorem collisionScale_pos (p : PMF α) {k : ℕ} (hk : 0 < k) : 0 < collisionScale p k :=
  Real.rpow_pos_of_pos (realPowerSum_pos p hk) _

theorem collisionScale_pow (p : PMF α) {k : ℕ} (hk : 0 < k) :
    collisionScale p k ^ k = realPowerSum p k := by
  simpa only [collisionScale, one_div] using
    Real.rpow_inv_natCast_pow (realPowerSum_pos p hk).le hk.ne'

theorem hasSum_mass_power (p : PMF α) {k : ℕ} (hk : 0 < k) :
    HasSum (fun i => mass p i ^ k) (realPowerSum p k) := by
  rw [realPowerSum_eq_tsum]
  simpa only [mass, ENNReal.toReal_pow] using
    ENNReal.hasSum_toReal (powerSum_ne_top p hk)

theorem hasSum_sourceRates_power (p : PMF α) {k : ℕ} (hk : 0 < k) :
    HasSum (fun i => (sourceRates p i : ℝ) ^ k) (collisionScale p k ^ k) := by
  rw [collisionScale_pow p hk]
  exact hasSum_mass_power p hk

theorem mass_le_collisionScale (p : PMF α) {k : ℕ} (hk : 0 < k) (i : α) :
    mass p i ≤ collisionScale p k :=
  rate_le_power_scale hk (mass_nonneg p) (collisionScale_pos p hk)
    (hasSum_sourceRates_power p hk) i

theorem collisionScale_le_one (p : PMF α) {k : ℕ} (hk : 0 < k) : collisionScale p k ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (collisionScale_pos p hk).le zero_le_one hk.ne').mp
  rw [collisionScale_pow p hk, one_pow]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using powerSum_le_one p hk)

variable [Countable α]

theorem source_poissonCounts_bounds (p : PMF α) (t : ℝ≥0) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal (Real.exp (-((collisionScale p k * t) ^ k / (k.factorial : ℝ)))) ≤
        poissonCountsLaw (sourceRates p) t (poissonNoCollision k) ∧
      poissonCountsLaw (sourceRates p) t (poissonNoCollision k) ≤
        ENNReal.ofReal (collisionPhi k (collisionScale p k * t)) :=
  poissonCounts_noCollision_bounds (sourceRates p) t hk (collisionScale_pos p hk)
    (hasSum_sourceRates_power p hk)

theorem source_poissonCounts_integral_bounds (p : PMF α) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) *
      Real.Gamma (1 + 1 / (k : ℝ)) / collisionScale p k) ≤
      (∫⁻ t : ℝ in Ioi 0, poissonCountsLaw (sourceRates p) t.toNNReal (poissonNoCollision k)) ∧
    (∫⁻ t : ℝ in Ioi 0, poissonCountsLaw (sourceRates p) t.toNNReal (poissonNoCollision k)) ≤
      ENNReal.ofReal ((k : ℝ) / collisionScale p k) :=
  poissonCounts_survival_integral_bounds (sourceRates p) hk (collisionScale_pos p hk)
    (hasSum_sourceRates_power p hk)

end ProbabilityPowering

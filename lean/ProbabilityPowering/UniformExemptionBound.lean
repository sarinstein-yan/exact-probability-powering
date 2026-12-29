import ProbabilityPowering.UniformSubsetTightness
import ProbabilityPowering.BlockOccurrence

set_option autoImplicit false

/-! # A vanishing uniform bound for a label's square-block exemption probability -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory
open scoped ENNReal

theorem uniformSource_apply_ofReal (n : ℕ) (a : Fin (n + 1)) :
    uniformSource n a = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
  rw [← uniformSource_mass n a]
  exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm

theorem uniformBlock_exempt_probability_le (n : ℕ) (a : Fin (n + 1)) :
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
      {B | a ∈ B.toCollisionMap.exempt} ≤ ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1)) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn
  calc
    _ ≤ uniformSource n a * meanBlockLength (uniformSource n) 2 (by decide) :=
      block_exempt_probability_le (uniformSource n) (by decide) a
    _ ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹) * ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) + 1)) := by
      rw [uniformSource_apply_ofReal]
      exact mul_le_mul' le_rfl (uniformBlockLength_lintegral_le n)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)]
      congr 1
      have hs2 := Real.sq_sqrt hn.le
      field_simp
      nlinarith

end ProbabilityPowering
import ProbabilityPowering.UniformDistinctCoefficient
import ProbabilityPowering.UniformFiniteExpectation

set_option autoImplicit false

/-! # Exact three-label square example

Every numerical identity below concerns the original three-label uniform
source and the actual sampler. Arithmetic is checked by the Lean kernel.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory
open scoped ENNReal Classical Polynomial

theorem positiveTruncatedExponential_two : positiveTruncatedExponential 2 = Polynomial.X := by
  norm_num [positiveTruncatedExponential, finiteCountPolynomial, Polynomial.X]

theorem truncatedExponential_two : truncatedExponential 2 = 1 + Polynomial.X := by
  norm_num [truncatedExponential, finiteCountPolynomial, Finset.sum_range_succ, Polynomial.X]

theorem uniformThreeSquare_distinct_one :
    uniformBlockDistinctLaw (Fin 3) 2 (by decide) 1 = (1 / 3 : ℝ≥0∞) := by
  rw [uniformBlockDistinctLaw_one_formula]
  norm_num

theorem uniformThreeSquare_distinct_two :
    uniformBlockDistinctLaw (Fin 3) 2 (by decide) 2 = (4 / 9 : ℝ≥0∞) := by
  apply (ENNReal.toReal_eq_toReal_iff' ((uniformBlockDistinctLaw (Fin 3) 2 (by decide)).apply_ne_top 2)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp
  rw [uniform_distinct_coefficient (by decide : 0 < 2) 2 (by decide)]
  norm_num [positiveTruncatedExponential_two]

theorem uniformThreeSquare_distinct_three :
    uniformBlockDistinctLaw (Fin 3) 2 (by decide) 3 = (2 / 9 : ℝ≥0∞) := by
  apply (ENNReal.toReal_eq_toReal_iff' ((uniformBlockDistinctLaw (Fin 3) 2 (by decide)).apply_ne_top 3)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp
  rw [uniform_distinct_coefficient (by decide : 0 < 2) 3 (by decide)]
  norm_num [positiveTruncatedExponential_two]

theorem uniformThreeSquare_meanCollisionTime :
    meanCollisionTime (PMF.uniformOfFintype (Fin 3)) 2 = (26 / 9 : ℝ) := by
  rw [uniform_meanCollisionTime_coefficient]
  have hp : (1 + Polynomial.X : ℝ[X]) ^ 3 =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
  norm_num [truncatedExponential_two, hp, Finset.sum_range_succ,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]

theorem uniformThreeSquare_kernel_22 :
    uniformCardinalityKernel (Fin 3) 2 (by decide) 2 2 = (14 / 27 : ℝ≥0∞) := by
  norm_num [uniformCardinalityKernel, Finset.sum_Icc_succ_top, Finset.sum_range_succ,
    hypergeometricMass, uniformThreeSquare_distinct_one, uniformThreeSquare_distinct_two,
    uniformThreeSquare_distinct_three]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

theorem uniformThreeSquare_kernel_32 :
    uniformCardinalityKernel (Fin 3) 2 (by decide) 3 2 = (4 / 9 : ℝ≥0∞) := by
  norm_num [uniformCardinalityKernel, Finset.sum_Icc_succ_top, Finset.sum_range_succ,
    hypergeometricMass, uniformThreeSquare_distinct_one, uniformThreeSquare_distinct_two,
    uniformThreeSquare_distinct_three]
  norm_num [ENNReal.div_self]

theorem uniformThreeSquare_kernel_33 :
    uniformCardinalityKernel (Fin 3) 2 (by decide) 3 3 = (2 / 9 : ℝ≥0∞) := by
  norm_num [uniformCardinalityKernel, Finset.sum_Icc_succ_top, Finset.sum_range_succ,
    hypergeometricMass, uniformThreeSquare_distinct_one, uniformThreeSquare_distinct_two,
    uniformThreeSquare_distinct_three]
  norm_num [ENNReal.div_self]

theorem uniformThreeSquare_remaining_two :
    uniformRemainingMaps (Fin 3) 2 (by decide) 2 = (27 / 13 : ℝ) := by
  rw [uniformRemainingMaps_recursion (by decide) 2 (by decide) (by decide)]
  norm_num [Finset.sum_range_succ, uniformRemainingMaps_zero,
    uniformRemainingMaps_one, uniformThreeSquare_kernel_22]

theorem uniformThreeSquare_remaining_three :
    uniformRemainingMaps (Fin 3) 2 (by decide) 3 = (225 / 91 : ℝ) := by
  rw [uniformRemainingMaps_recursion (by decide) 3 (by decide) (by decide)]
  norm_num [Finset.sum_range_succ, uniformRemainingMaps_zero, uniformRemainingMaps_one,
    uniformThreeSquare_remaining_two, uniformThreeSquare_kernel_32, uniformThreeSquare_kernel_33]

theorem uniformThreeSquare_meanMapCount :
    (meanMapCount (PMF.uniformOfFintype (Fin 3)) 2 (by decide)).toReal = (225 / 91 : ℝ) := by
  rw [uniform_meanMapCount_eq_remaining_real (by decide) (by decide)]
  exact uniformThreeSquare_remaining_three

theorem uniformThreeSquare_meanOracleCost :
    meanOracleCost (PMF.uniformOfFintype (Fin 3)) 2 = (50 / 7 : ℝ) := by
  rw [meanOracleCost_wald (PMF.uniformOfFintype (Fin 3)) (by decide : 0 < 2),
    ← meanMapCount_eq_decodedTime, uniformThreeSquare_meanCollisionTime,
    uniformThreeSquare_meanMapCount]
  norm_num

end ProbabilityPowering

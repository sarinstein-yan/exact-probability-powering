import ProbabilityPowering.MainTextCorollaries
import ProbabilityPowering.PoissonCounts
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

/-! # Exact analytic examples in the paper

These statements certify rational reference values and a Poisson counterexample.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

def manuscriptFourLabelSource : PMF (Fin 4) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![1 / 2, 1 / 4, 1 / 8, 1 / 8] i : ℝ))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by fin_cases i <;> norm_num)]
      norm_num [Fin.sum_univ_succ])

theorem manuscriptFourLabel_squared (i : Fin 4) :
    mass (powered manuscriptFourLabelSource 2 (by decide)) i =
      (![16, 4, 1, 1] i : ℝ) / 22 := by
  rw [powered_mass, realPowerSum_eq_tsum, tsum_fintype]
  fin_cases i <;>
    norm_num [mass, Fin.sum_univ_succ,
      manuscriptFourLabelSource, PMF.ofFintype_apply]

theorem poisson_one_two_exact :
    ((poissonPMF 1).toMeasure {n : ℕ | 1 ≤ n ∧ n < 3}).toReal =
      3 / (2 * Real.exp 1) := by
  have he : {n : ℕ | 1 ≤ n ∧ n < 3} = ({1, 2} : Finset ℕ) := by
    ext n
    simp only [mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [he, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_finset]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change (ENNReal.ofReal (poissonPMFReal 1 1) +
    ENNReal.ofReal (poissonPMFReal 1 2)).toReal = _
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal poissonPMFReal_nonneg,
    ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  norm_num [poissonPMFReal]
  rw [Real.exp_neg]
  ring

theorem poisson_window_exceeds_half :
    (1 / 2 : ℝ) < ((poissonPMF 1).toMeasure {n : ℕ | 1 ≤ n ∧ n < 3}).toReal := by
  rw [poisson_one_two_exact]
  apply (lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos 1))).mpr
  nlinarith [Real.exp_one_lt_three]

theorem doubled_poisson_window_exceeds_one :
    (1 : ℝ) < 2 * ((poissonPMF 1).toMeasure {n : ℕ | 1 ≤ n ∧ n < 3}).toReal := by
  linarith [poisson_window_exceeds_half]

end ProbabilityPowering

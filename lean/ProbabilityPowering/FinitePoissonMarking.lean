import ProbabilityPowering.MultinomialCounts
import ProbabilityPowering.CollisionScale

set_option autoImplicit false

/-! # Independent Poisson label counts for a finite source alphabet -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [Fintype α]

theorem prod_poissonPMFReal_source (p : PMF α) (t : ℝ≥0) (g : α → ℕ) :
    (∏ a, poissonPMFReal (sourceRates p a * t) (g a)) =
      Real.exp (-(t : ℝ)) * (t : ℝ) ^ (∑ a, g a) * countWeight p g := by
  have hm : (∑ a, mass p a) = 1 := by simpa only [tsum_fintype] using tsum_mass p
  have hs : (∑ a, -(mass p a * (t : ℝ))) = -(t : ℝ) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hm, one_mul]
  have he : (∏ a, Real.exp (-(mass p a * (t : ℝ)))) = Real.exp (-(t : ℝ)) := by
    rw [← Real.exp_sum, hs]
  calc
    (∏ a, poissonPMFReal (sourceRates p a * t) (g a)) =
        ∏ a, Real.exp (-(mass p a * (t : ℝ))) * (t : ℝ) ^ g a *
          (mass p a ^ g a / (g a).factorial) := by
      apply Finset.prod_congr rfl
      intro a ha
      change Real.exp (-(mass p a * (t : ℝ))) * (mass p a * (t : ℝ)) ^ g a /
        (g a).factorial = _
      rw [mul_pow]
      ring
    _ = (∏ a, Real.exp (-(mass p a * (t : ℝ)))) *
        (∏ a, (t : ℝ) ^ g a) * countWeight p g := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      rfl
    _ = _ := by rw [he, Finset.prod_pow_eq_pow_sum]

variable [DecidableEq α]

theorem markedCountLaw_apply_exp (p : PMF α) (t : ℝ≥0) (g : α → ℕ) :
    markedCountLaw p t g =
      ENNReal.ofReal (Real.exp (-(t : ℝ)) * (t : ℝ) ^ (∑ a, g a) * countWeight p g) := by
  rw [markedCountLaw_apply_finite]
  change ENNReal.ofReal (poissonPMFReal t (∑ a, g a)) *
    ENNReal.ofReal (((∑ a, g a).factorial : ℝ) * countWeight p g) = _
  rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg]
  congr 1
  rw [poissonPMFReal]
  have hf : ((∑ a, g a).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (∑ a, g a)
  field_simp

theorem markedCountLaw_apply_product (p : PMF α) (t : ℝ≥0) (g : α → ℕ) :
    markedCountLaw p t g = ∏ a, poissonPMF (sourceRates p a * t) (g a) := by
  rw [markedCountLaw_apply_exp, ← prod_poissonPMFReal_source p t g,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => poissonPMFReal_nonneg)]
  rfl

theorem markedCountLaw_eq_poissonCounts_finite (p : PMF α) (t : ℝ≥0) :
    (markedCountLaw p t).toMeasure = poissonCountsLaw (sourceRates p) t := by
  apply Measure.ext_of_singleton
  intro g
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g), markedCountLaw_apply_product]
  have he : ({g} : Set (α → ℕ)) = Set.univ.pi (fun a => {g a}) := by
    ext f
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact funext_iff
  have hm : ∀ a : α, MeasurableSet ({g a} : Set ℕ) := fun a => measurableSet_singleton (g a)
  rw [he, poissonCountsLaw, Measure.infinitePi_pi_univ _ hm, tprod_fintype]
  simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end ProbabilityPowering

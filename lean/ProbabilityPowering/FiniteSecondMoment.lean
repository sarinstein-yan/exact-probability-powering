import ProbabilityPowering.SubsetFactorialMoments
import Mathlib.Probability.ConditionalProbability

set_option autoImplicit false

/-! # Finite probability spaces: variance from a second factorial moment -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

theorem finiteDomain_integrable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    Integrable f μ := by
  apply Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ ω, ‖f ω‖)
  exact Eventually.of_forall (fun ω => Finset.single_le_sum (fun x _ => norm_nonneg (f x))
    (Finset.mem_univ ω))

theorem integral_cond_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E) (f : Ω → ℝ) :
    (∫ ω, f ω ∂cond μ E) = (∫ ω, E.indicator f ω ∂μ) / μ.real E := by
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_indicator hE, ENNReal.toReal_inv]
  simp only [Measure.real, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem finite_nat_centered_second_moment {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℕ) :
    (∫ ω, ((Z ω : ℝ) - ∫ u, (Z u : ℝ) ∂μ) ^ 2 ∂μ) =
      (∫ ω, (Z ω : ℝ) * ((Z ω : ℝ) - 1) ∂μ) +
        (∫ ω, (Z ω : ℝ) ∂μ) - (∫ ω, (Z ω : ℝ) ∂μ) ^ 2 := by
  let M := ∫ ω, (Z ω : ℝ) ∂μ
  have he (ω : Ω) : ((Z ω : ℝ) - M) ^ 2 =
      (Z ω : ℝ) * ((Z ω : ℝ) - 1) + (1 - 2 * M) * (Z ω : ℝ) + M ^ 2 := by ring
  change (∫ ω, ((Z ω : ℝ) - M) ^ 2 ∂μ) = _
  simp_rw [he]
  rw [integral_add (finiteDomain_integrable μ _) (integrable_const _),
    integral_add (finiteDomain_integrable μ _) (finiteDomain_integrable μ _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  change _ + (1 - 2 * M) * M + M ^ 2 = _ + M - M ^ 2
  ring

theorem finite_nat_variance_le_mean {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℕ)
    (hsecond : (∫ ω, (Z ω : ℝ) * ((Z ω : ℝ) - 1) ∂μ) ≤
      (∫ ω, (Z ω : ℝ) ∂μ) ^ 2) :
    (∫ ω, ((Z ω : ℝ) - ∫ u, (Z u : ℝ) ∂μ) ^ 2 ∂μ) ≤ ∫ ω, (Z ω : ℝ) ∂μ := by
  rw [finite_nat_centered_second_moment]
  linarith

theorem finite_nat_small_probability_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℕ)
    (hvar : (∫ ω, ((Z ω : ℝ) - ∫ u, (Z u : ℝ) ∂μ) ^ 2 ∂μ) ≤ ∫ ω, (Z ω : ℝ) ∂μ)
    (hmean : 1 < ∫ ω, (Z ω : ℝ) ∂μ) :
    μ.real {ω | Z ω ≤ 1} ≤ (∫ ω, (Z ω : ℝ) ∂μ) / ((∫ ω, (Z ω : ℝ) ∂μ) - 1) ^ 2 := by
  let M := ∫ ω, (Z ω : ℝ) ∂μ
  have hi : (M - 1) ^ 2 * μ.real {ω | Z ω ≤ 1} ≤
      ∫ ω, ((Z ω : ℝ) - M) ^ 2 ∂μ := by
    have he : (∫ ω, ({ω | Z ω ≤ 1}).indicator (fun _ => (M - 1) ^ 2) ω ∂μ) =
        (M - 1) ^ 2 * μ.real {ω | Z ω ≤ 1} := by
      rw [integral_indicator_const _ (Set.to_countable _).measurableSet]
      simp only [smul_eq_mul, mul_comm]
    rw [← he]
    apply integral_mono (finiteDomain_integrable μ _) (finiteDomain_integrable μ _)
    intro ω
    by_cases hω : Z ω ≤ 1
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ 1} from hω)]
      have hz : (Z ω : ℝ) ≤ 1 := by exact_mod_cast hω
      have hm : 1 < M := hmean
      nlinarith [mul_nonneg (sub_nonneg.mpr hz)
        (show 0 ≤ 2 * M - (Z ω : ℝ) - 1 by linarith)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ 1} from hω)]
      exact sq_nonneg _
  have hp : 0 < (M - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hmean)
  apply (le_div_iff₀ hp).mpr
  simpa only [mul_comm] using hi.trans hvar

theorem mean_div_centered_square_le (M : ℝ) (hM : 2 ≤ M) :
    M / (M - 1) ^ 2 ≤ 4 / M := by
  have hm : 0 < M := by linarith
  have hd : 0 < (M - 1) ^ 2 := sq_pos_of_pos (by linarith)
  apply (div_le_div_iff₀ hd hm).mpr
  nlinarith [mul_nonneg (show 0 ≤ M - 2 by linarith) (show 0 ≤ 3 * M - 2 by linarith)]

end ProbabilityPowering

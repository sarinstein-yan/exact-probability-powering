import ProbabilityPowering.SubsetFactorialMoments
import Mathlib.Data.Nat.Choose.Sum

set_option autoImplicit false

/-! # Finite Bonferroni bounds, with explicit conditional moment sums -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

def alternatingChooseSum (z t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (Nat.choose z r : ℝ)

theorem alternatingChooseSum_succ (z t : ℕ) :
    alternatingChooseSum (z + 1) t = (-1 : ℝ) ^ t * (Nat.choose z t : ℝ) := by
  unfold alternatingChooseSum
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := z) (m := t))

theorem alternatingChooseSum_zero (t : ℕ) : alternatingChooseSum 0 t = 1 := by
  unfold alternatingChooseSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
  · simp

theorem alternatingChooseSum_bonferroni (z t : ℕ) :
    alternatingChooseSum z (2 * t + 1) ≤ (if z = 0 then (1 : ℝ) else 0) ∧
      (if z = 0 then (1 : ℝ) else 0) ≤ alternatingChooseSum z (2 * t) := by
  cases z with
  | zero => simp [alternatingChooseSum_zero]
  | succ z =>
    simp only [Nat.add_one_ne_zero, if_false, alternatingChooseSum_succ,
      pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

section FiniteConditioning

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

def conditionalChooseMoment (E : Set Ω) (Z : Ω → ℕ) (r : ℕ) : ℝ :=
  (∫ ω, (if ω ∈ E then (Nat.choose (Z ω) r : ℝ) else 0) ∂μ) / μ.real E

theorem conditional_alternating_integral (E : Set Ω) (Z : Ω → ℕ) (t : ℕ) :
    (∫ ω, (if ω ∈ E then alternatingChooseSum (Z ω) t else 0) ∂μ) / μ.real E =
      ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * conditionalChooseMoment μ E Z r := by
  have he (ω : Ω) : (if ω ∈ E then alternatingChooseSum (Z ω) t else 0) =
      ∑ r ∈ Finset.range (t + 1),
        (-1 : ℝ) ^ r * (if ω ∈ E then (Nat.choose (Z ω) r : ℝ) else 0) := by
    by_cases h : ω ∈ E <;> simp [h, alternatingChooseSum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_const_mul, mul_div_assoc]
  rfl

theorem finite_conditional_bonferroni (E : Set Ω) (Z : Ω → ℕ) (t : ℕ) :
    (∑ r ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ r * conditionalChooseMoment μ E Z r) ≤
      μ.real (E ∩ {ω | Z ω = 0}) / μ.real E ∧
    μ.real (E ∩ {ω | Z ω = 0}) / μ.real E ≤
      ∑ r ∈ Finset.range (2 * t + 1), (-1 : ℝ) ^ r * conditionalChooseMoment μ E Z r := by
  have hzero : (∫ ω, (if ω ∈ E then (if Z ω = 0 then (1 : ℝ) else 0) else 0) ∂μ) =
      μ.real (E ∩ {ω | Z ω = 0}) := by
    have he : (fun ω => if ω ∈ E then (if Z ω = 0 then (1 : ℝ) else 0) else 0) =
        (E ∩ {ω | Z ω = 0}).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hE : ω ∈ E <;> by_cases hZ : Z ω = 0 <;> simp [hE, hZ]
    rw [he, integral_indicator_const 1 (Set.to_countable _).measurableSet]
    simp
  have hlo : (∫ ω, (if ω ∈ E then alternatingChooseSum (Z ω) (2 * t + 1) else 0) ∂μ) ≤
      μ.real (E ∩ {ω | Z ω = 0}) := by
    rw [← hzero]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro ω
    dsimp only
    by_cases hE : ω ∈ E
    · simp only [if_pos hE]
      exact (alternatingChooseSum_bonferroni (Z ω) t).1
    · simp only [if_neg hE, le_refl]
  have hhi : μ.real (E ∩ {ω | Z ω = 0}) ≤
      ∫ ω, (if ω ∈ E then alternatingChooseSum (Z ω) (2 * t) else 0) ∂μ := by
    rw [← hzero]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro ω
    dsimp only
    by_cases hE : ω ∈ E
    · simp only [if_pos hE]
      exact (alternatingChooseSum_bonferroni (Z ω) t).2
    · simp only [if_neg hE, le_refl]
  have hlo' := div_le_div_of_nonneg_right hlo (measureReal_nonneg : 0 ≤ μ.real E)
  have hhi' := div_le_div_of_nonneg_right hhi (measureReal_nonneg : 0 ≤ μ.real E)
  rw [conditional_alternating_integral] at hlo' hhi'
  exact ⟨hlo', hhi'⟩

end FiniteConditioning
end ProbabilityPowering

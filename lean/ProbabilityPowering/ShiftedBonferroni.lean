import ProbabilityPowering.BonferroniMoments

set_option autoImplicit false

/-! # Bonferroni bounds for every point mass, not just zero -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem choose_shift_product (z j r : ℕ) :
    Nat.choose z j * Nat.choose (z - j) r =
      Nat.choose (j + r) j * Nat.choose z (j + r) := by
  have h := Nat.choose_mul (n := z) (k := j + r) (s := j) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact h.symm.trans (Nat.mul_comm _ _)

def shiftedAlternatingChooseSum (z j t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r *
    (Nat.choose (j + r) j : ℝ) * (Nat.choose z (j + r) : ℝ)

theorem shiftedAlternatingChooseSum_eq (z j t : ℕ) :
    shiftedAlternatingChooseSum z j t =
      (Nat.choose z j : ℝ) * alternatingChooseSum (z - j) t := by
  unfold shiftedAlternatingChooseSum alternatingChooseSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h : (Nat.choose z j : ℝ) * (Nat.choose (z - j) r : ℝ) =
      (Nat.choose (j + r) j : ℝ) * (Nat.choose z (j + r) : ℝ) := by
    exact_mod_cast choose_shift_product z j r
  calc
    _ = (-1 : ℝ) ^ r * ((Nat.choose (j + r) j : ℝ) *
        (Nat.choose z (j + r) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ r * ((Nat.choose z j : ℝ) * (Nat.choose (z - j) r : ℝ)) := by rw [h]
    _ = _ := by ring

theorem choose_mul_zero_indicator (z j : ℕ) :
    (Nat.choose z j : ℝ) * (if z - j = 0 then 1 else 0) =
      if z = j then 1 else 0 := by
  by_cases hz : z = j
  · subst z
    simp
  · by_cases hj : j ≤ z
    · have hsub : z - j ≠ 0 := by omega
      simp only [if_neg hsub, mul_zero, if_neg hz]
    · rw [Nat.choose_eq_zero_of_lt (by omega : z < j), Nat.cast_zero, zero_mul, if_neg hz]

theorem shiftedAlternatingChooseSum_bonferroni (z j t : ℕ) :
    shiftedAlternatingChooseSum z j (2 * t + 1) ≤ (if z = j then (1 : ℝ) else 0) ∧
      (if z = j then (1 : ℝ) else 0) ≤ shiftedAlternatingChooseSum z j (2 * t) := by
  have h := alternatingChooseSum_bonferroni (z - j) t
  have hlo := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (Nat.choose z j) : (0 : ℝ) ≤ _)
  have hhi := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (Nat.choose z j) : (0 : ℝ) ≤ _)
  rw [choose_mul_zero_indicator] at hlo hhi
  rw [shiftedAlternatingChooseSum_eq, shiftedAlternatingChooseSum_eq]
  exact ⟨hlo, hhi⟩

section FiniteConditioning

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

theorem conditional_shifted_alternating_integral (E : Set Ω) (Z : Ω → ℕ) (j t : ℕ) :
    (∫ ω, (if ω ∈ E then shiftedAlternatingChooseSum (Z ω) j t else 0) ∂μ) / μ.real E =
      ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
        conditionalChooseMoment μ E Z (j + r) := by
  have he (ω : Ω) : (if ω ∈ E then shiftedAlternatingChooseSum (Z ω) j t else 0) =
      ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
        (if ω ∈ E then (Nat.choose (Z ω) (j + r) : ℝ) else 0) := by
    by_cases h : ω ∈ E <;> simp [h, shiftedAlternatingChooseSum]
  simp_rw [he]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_const_mul, mul_div_assoc]
  rfl

theorem finite_conditional_point_bonferroni (E : Set Ω) (Z : Ω → ℕ) (j t : ℕ) :
    (∑ r ∈ Finset.range (2 * t + 2), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
      conditionalChooseMoment μ E Z (j + r)) ≤ μ.real (E ∩ {ω | Z ω = j}) / μ.real E ∧
    μ.real (E ∩ {ω | Z ω = j}) / μ.real E ≤
      ∑ r ∈ Finset.range (2 * t + 1), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
        conditionalChooseMoment μ E Z (j + r) := by
  have hpoint : (∫ ω, (if ω ∈ E then (if Z ω = j then (1 : ℝ) else 0) else 0) ∂μ) =
      μ.real (E ∩ {ω | Z ω = j}) := by
    have he : (fun ω => if ω ∈ E then (if Z ω = j then (1 : ℝ) else 0) else 0) =
        (E ∩ {ω | Z ω = j}).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hE : ω ∈ E <;> by_cases hZ : Z ω = j <;> simp [hE, hZ]
    rw [he, integral_indicator_const 1 (Set.to_countable _).measurableSet]
    simp
  have hlo : (∫ ω, (if ω ∈ E then shiftedAlternatingChooseSum (Z ω) j (2 * t + 1) else 0) ∂μ) ≤
      μ.real (E ∩ {ω | Z ω = j}) := by
    rw [← hpoint]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro ω
    dsimp only
    by_cases hE : ω ∈ E
    · simp only [if_pos hE]
      exact (shiftedAlternatingChooseSum_bonferroni (Z ω) j t).1
    · simp only [if_neg hE, le_refl]
  have hhi : μ.real (E ∩ {ω | Z ω = j}) ≤
      ∫ ω, (if ω ∈ E then shiftedAlternatingChooseSum (Z ω) j (2 * t) else 0) ∂μ := by
    rw [← hpoint]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro ω
    dsimp only
    by_cases hE : ω ∈ E
    · simp only [if_pos hE]
      exact (shiftedAlternatingChooseSum_bonferroni (Z ω) j t).2
    · simp only [if_neg hE, le_refl]
  have hlo' := div_le_div_of_nonneg_right hlo (measureReal_nonneg : 0 ≤ μ.real E)
  have hhi' := div_le_div_of_nonneg_right hhi (measureReal_nonneg : 0 ≤ μ.real E)
  rw [conditional_shifted_alternating_integral] at hlo' hhi'
  exact ⟨hlo', hhi'⟩

end FiniteConditioning
end ProbabilityPowering

import ProbabilityPowering.ClockDivergence

set_option autoImplicit false

/-!
# Exponential residual waiting time as a measure identity

The tail restriction and translation are part of the statement. This supplies
a reusable kernel identity when the elapsed waiting time depends on a past
prefix, without assuming independence at a random observation index.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

theorem unitExp_Ioi_all (t : ℝ) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-max t 0)) := by
  by_cases ht : 0 ≤ t
  · simpa only [max_eq_left ht] using unitExp_Ioi ht
  · have ht0 : t ≤ 0 := (lt_of_not_ge ht).le
    have hz : expMeasure 1 (Ioi (0 : ℝ)) = 1 := by
      simpa using unitExp_Ioi (t := 0) le_rfl
    have h : expMeasure 1 (Ioi t) = 1 :=
      le_antisymm prob_le_one (hz ▸ measure_mono (Ioi_subset_Ioi ht0))
    simpa only [max_eq_right ht0, neg_zero, Real.exp_zero, ENNReal.ofReal_one] using h

theorem unitExp_residual_law {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure 1).restrict (Ioi t)).map (fun x : ℝ => x - t) =
      ENNReal.ofReal (Real.exp (-t)) • expMeasure 1 := by
  let μ := ((expMeasure 1).restrict (Ioi t)).map (fun x : ℝ => x - t)
  let c := ENNReal.ofReal (Real.exp (-t))
  let ν := c • expMeasure 1
  have hf : Measurable (fun x : ℝ => x - t) := by fun_prop
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, c]⟩
  have htotal : μ univ = ν univ := by
    dsimp only [μ, ν, c]
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp [unitExp_Ioi ht]
  have htail (u : ℝ) : μ (Ioi u) = ν (Ioi u) := by
    have he : ((fun x : ℝ => x - t) ⁻¹' Ioi u) ∩ Ioi t = Ioi (t + max u 0) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      by_cases hu : 0 ≤ u
      · rw [max_eq_left hu]
        constructor
        · rintro ⟨h, _⟩; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
      · have hu0 : u ≤ 0 := (lt_of_not_ge hu).le
        rw [max_eq_right hu0, add_zero]
        exact ⟨And.right, fun h => ⟨by linarith, h⟩⟩
    dsimp only [μ, ν, c]
    rw [Measure.map_apply hf measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage hf), he,
      unitExp_Ioi (add_nonneg ht (le_max_right u 0)), Measure.smul_apply, smul_eq_mul,
      unitExp_Ioi_all, ← ENNReal.ofReal_mul (Real.exp_pos (-t)).le]
    congr 1
    rw [neg_add, Real.exp_add]
  apply Measure.ext_of_Iic μ ν
  intro u
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), htotal, htail]

theorem unitExp_residual_event {t : ℝ} (ht : 0 ≤ t) (B : Set ℝ) (hB : MeasurableSet B) :
    expMeasure 1 {x | t < x ∧ x - t ∈ B} =
      ENNReal.ofReal (Real.exp (-t)) * expMeasure 1 B := by
  have hf : Measurable (fun x : ℝ => x - t) := by fun_prop
  have h := congrArg (fun μ : Measure ℝ => μ B) (unitExp_residual_law ht)
  dsimp only at h
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hB.preimage hf),
    Measure.smul_apply, smul_eq_mul] at h
  simpa only [mem_preimage, mem_Ioi, inter_comm] using h

theorem unitExp_residual_lintegral {t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in Ioi t, f (x - t) ∂expMeasure 1) =
      ENNReal.ofReal (Real.exp (-t)) * ∫⁻ x, f x ∂expMeasure 1 := by
  rw [← lintegral_map hf (by fun_prop : Measurable (fun x : ℝ => x - t)),
    unitExp_residual_law ht, lintegral_smul_measure]
  rfl

theorem unitExp_residual_kernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℝ) (hh : ∀ ω, 0 ≤ h ω) (f : Ω → ℝ → ℝ≥0∞)
    (hf : ∀ ω, Measurable (f ω)) :
    (∫⁻ ω, ∫⁻ x in Ioi (h ω), f ω (x - h ω) ∂expMeasure 1 ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-h ω)) * (∫⁻ x, f ω x ∂expMeasure 1) ∂μ := by
  apply lintegral_congr
  intro ω
  exact unitExp_residual_lintegral (hh ω) (f ω) (hf ω)

end ProbabilityPowering

import ProbabilityPowering.ClockRestart

set_option autoImplicit false

/-! # Conditional law of the actual future clock after time t -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

def clockPastWeight (n : ℕ) (t : ℝ) (A : Set (Fin n → ℝ)) (v : Fin n → ℝ) : ℝ≥0∞ :=
  if v ∈ A ∧ (∑ i, v i) ≤ t then ENNReal.ofReal (Real.exp (-(t - ∑ i, v i))) else 0

theorem exponentialClocks_window_restart_formula (n : ℕ) (t : ℝ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    exponentialClocks {ξ | ξ ∈ clockWindow n t ∧ clockVector n ξ ∈ A ∧
        clockRestart n t ξ ∈ B} =
      (∫⁻ v, clockPastWeight n t A v ∂finiteClockLaw n) * exponentialClocks B := by
  let E : Set (ℕ → ℝ) := {ξ | ξ ∈ clockWindow n t ∧ clockVector n ξ ∈ A ∧
    clockRestart n t ξ ∈ B}
  have hE : MeasurableSet E := (measurableSet_clockWindow n t).inter
    ((hA.preimage (measurable_clockVector n)).inter
      (hB.preimage (measurable_clockRestart n t)))
  calc
    _ = (((finiteClockLaw n).prod exponentialClocks).map
        (fun z => clockJoin n z.1 z.2)) E := by rw [finiteClockLaw_join_law]
    _ = ((finiteClockLaw n).prod exponentialClocks)
        ((fun z => clockJoin n z.1 z.2) ⁻¹' E) :=
      Measure.map_apply (measurable_clockJoin n) hE
    _ = ∫⁻ v, exponentialClocks
        (Prod.mk v ⁻¹' ((fun z => clockJoin n z.1 z.2) ⁻¹' E)) ∂finiteClockLaw n :=
      Measure.prod_apply (hE.preimage (measurable_clockJoin n))
    _ = ∫⁻ v, clockPastWeight n t A v * exponentialClocks B ∂finiteClockLaw n := by
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ A ∧ (∑ i, v i) ≤ t
      · have he : (Prod.mk v ⁻¹' ((fun z => clockJoin n z.1 z.2) ⁻¹' E)) =
            {η | t - ∑ i, v i < η 0 ∧ clockResidual (t - ∑ i, v i) η ∈ B} := by
          ext η
          change (clockJoin n v η ∈ clockWindow n t ∧ clockVector n (clockJoin n v η) ∈ A ∧
            clockRestart n t (clockJoin n v η) ∈ B) ↔ _
          rw [clockWindow_join_iff, clockVector_join, clockRestart_join]
          simp only [hv.1, hv.2, true_and, mem_setOf_eq]
        rw [he, exponentialClocks_residual_event (sub_nonneg.mpr hv.2) B hB]
        simp only [clockPastWeight, if_pos hv]
      · have he : (Prod.mk v ⁻¹' ((fun z => clockJoin n z.1 z.2) ⁻¹' E)) = ∅ := by
          ext η
          change (clockJoin n v η ∈ clockWindow n t ∧ clockVector n (clockJoin n v η) ∈ A ∧
            clockRestart n t (clockJoin n v η) ∈ B) ↔ False
          rw [clockWindow_join_iff, clockVector_join, clockRestart_join]
          constructor
          · rintro ⟨⟨hs, _⟩, ha, _⟩
            exact hv ⟨ha, hs⟩
          · exact False.elim
        rw [he, measure_empty]
        simp only [clockPastWeight, if_neg hv, zero_mul]
    _ = _ := lintegral_mul_const' _ _ (measure_ne_top _ _)

theorem exponentialClocks_window_restart_independent (n : ℕ) (t : ℝ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    exponentialClocks {ξ | ξ ∈ clockWindow n t ∧ clockVector n ξ ∈ A ∧
        clockRestart n t ξ ∈ B} =
      exponentialClocks {ξ | ξ ∈ clockWindow n t ∧ clockVector n ξ ∈ A} *
        exponentialClocks B := by
  have h := exponentialClocks_window_restart_formula n t A hA univ MeasurableSet.univ
  simp only [mem_univ, and_true, measure_univ, mul_one] at h
  rw [exponentialClocks_window_restart_formula n t A hA B hB, h]

theorem exponentialClocks_count_restart_independent {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    exponentialClocks {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A ∧
        clockRestart n t ξ ∈ B} =
      exponentialClocks {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A} *
        exponentialClocks B := by
  have he : {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A ∧ clockRestart n t ξ ∈ B} =ᵐ[exponentialClocks]
      {ξ | ξ ∈ clockWindow n t ∧ clockVector n ξ ∈ A ∧ clockRestart n t ξ ∈ B} := by
    apply eventuallyEq_set.mpr
    filter_upwards [exponentialClocks_ae_pos] with ξ hξ
    exact and_congr_left (fun _ => clockCount_eq_iff (fun r => (hξ r).le) ht n)
  have heA : {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A} =ᵐ[exponentialClocks]
      {ξ | ξ ∈ clockWindow n t ∧ clockVector n ξ ∈ A} := by
    apply eventuallyEq_set.mpr
    filter_upwards [exponentialClocks_ae_pos] with ξ hξ
    exact and_congr_left (fun _ => clockCount_eq_iff (fun r => (hξ r).le) ht n)
  rw [measure_congr he, measure_congr heA]
  exact exponentialClocks_window_restart_independent n t A hA B hB

theorem exponentialClocks_increment_prefix_probability (t u : ℝ≥0) (n m : ℕ)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    exponentialClocks {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A ∧
        clockCount ξ ((t : ℝ) + u) = n + m} =
      exponentialClocks {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A} *
        poissonPMF u m := by
  let B : Set (ℕ → ℝ) := {η | clockCount η u = m}
  have hB : MeasurableSet B := measurableSet_clockCount_eq u m
  have he : {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A ∧
      clockCount ξ ((t : ℝ) + u) = n + m} =ᵐ[exponentialClocks]
      {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ A ∧ clockRestart n t ξ ∈ B} := by
    apply eventuallyEq_set.mpr
    filter_upwards [exponentialClocks_ae_pos] with ξ hξ
    by_cases hn : clockCount ξ t = n
    · simp only [mem_setOf_eq, hn, true_and, B]
      exact and_congr_right (fun _ =>
        (clockRestart_count_iff hξ t.coe_nonneg u.coe_nonneg hn m).symm)
    · simp only [hn, false_and]
  rw [measure_congr he, exponentialClocks_count_restart_independent t.coe_nonneg n A hA B hB]
  rw [show exponentialClocks B = poissonPMF u m from exponentialClocks_count_mass u m]

theorem exponentialClocks_two_time_probability (t u : ℝ≥0) (n m : ℕ) :
    exponentialClocks {ξ | clockCount ξ t = n ∧ clockCount ξ ((t : ℝ) + u) = n + m} =
      poissonPMF t n * poissonPMF u m := by
  have h := exponentialClocks_increment_prefix_probability t u n m univ MeasurableSet.univ
  simpa only [mem_univ, true_and, and_true, exponentialClocks_count_mass] using h

end ProbabilityPowering

import ProbabilityPowering.PredictableCost
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-! # Exact tail expectations for extended-natural random variables -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem enat_truncated_tail_identity (t : WithTop ℕ) (R : ℕ) :
    (if (R : WithTop ℕ) < t then ENat.toENNReal t else 0) =
      (R : ℝ≥0∞) * (if (R : WithTop ℕ) < t then 1 else 0) +
        ∑' l : ℕ, if ((R + l : ℕ) : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0 := by
  let f : ℕ → ℝ≥0∞ := fun j => if (j : WithTop ℕ) < t then 1 else 0
  have hsum : ∑' j, f j = ENat.toENNReal t :=
    tsum_requestIndicator (α := Unit) (fun _ => t) (fun _ => ())
  have hsplit : (∑ j ∈ Finset.range R, f j) + (∑' l : ℕ, f (l + R)) = ∑' j, f j :=
    (ENNReal.summable (f := fun l => f (l + R))).sum_add_tsum_nat_add'
  by_cases ht : (R : WithTop ℕ) < t
  · rw [if_pos ht, if_pos ht, mul_one, ← hsum, ← hsplit]
    have hp : ∑ j ∈ Finset.range R, f j = R := by
      have he : ∀ j ∈ Finset.range R, f j = 1 := by
        intro j hj
        have hlt : (j : WithTop ℕ) < t :=
          (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)).trans ht
        simp only [f, if_pos hlt]
      simp only [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [hp]
    congr 1
    apply tsum_congr
    intro l
    simp only [f, Nat.add_comm]
  · rw [if_neg ht, if_neg ht, mul_zero, zero_add]
    have he (l : ℕ) : (if ((R + l : ℕ) : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0) = 0 := by
      apply if_neg
      intro h
      exact ht ((WithTop.coe_le_coe.mpr (Nat.le_add_right R l)).trans_lt h)
    simp only [he, tsum_zero]

theorem lintegral_enat_truncated {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (τ : Ω → WithTop ℕ)
    (hτ : ∀ j : ℕ, MeasurableSet {ω | (j : WithTop ℕ) < τ ω}) (R : ℕ) :
    (∫⁻ ω, (if (R : WithTop ℕ) < τ ω then ENat.toENNReal (τ ω) else 0) ∂μ) =
      (R : ℝ≥0∞) * μ {ω | (R : WithTop ℕ) < τ ω} +
        ∑' l : ℕ, μ {ω | ((R + l : ℕ) : WithTop ℕ) < τ ω} := by
  let f : ℕ → Ω → ℝ≥0∞ := fun j ω => if (j : WithTop ℕ) < τ ω then 1 else 0
  have hf (j : ℕ) : Measurable (f j) :=
    Measurable.ite (hτ j) measurable_const measurable_const
  have hi (j : ℕ) : (∫⁻ ω, f j ω ∂μ) = μ {ω | (j : WithTop ℕ) < τ ω} := by
    have he : f j = {ω | (j : WithTop ℕ) < τ ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp only [f, Set.indicator, Set.mem_setOf_eq]
    rw [he, lintegral_indicator_const (hτ j) 1, one_mul]
  simp_rw [enat_truncated_tail_identity]
  change (∫⁻ ω, (R : ℝ≥0∞) * f R ω + ∑' l, f (R + l) ω ∂μ) = _
  rw [lintegral_add_left (measurable_const.mul (hf R)), lintegral_const_mul _ (hf R),
    lintegral_tsum (fun l => (hf (R + l)).aemeasurable), hi]
  simp only [hi]

end ProbabilityPowering

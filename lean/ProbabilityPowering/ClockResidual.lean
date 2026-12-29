import ProbabilityPowering.ClockSplit
import ProbabilityPowering.ExponentialResidual

set_option autoImplicit false

/-! # Residual exponential stream after a censored first waiting time -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

def clockResidual (t : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  clockCons (ξ 0 - t) (clockSuffix 1 ξ)

theorem clockResidual_zero (t : ℝ) (ξ : ℕ → ℝ) : clockResidual t ξ 0 = ξ 0 - t := rfl

theorem clockResidual_succ (t : ℝ) (ξ : ℕ → ℝ) (r : ℕ) :
    clockResidual t ξ (r + 1) = ξ (r + 1) := by
  simp [clockResidual, clockCons, clockSuffix, Nat.add_comm]

theorem clockResidual_cons (t x : ℝ) (η : ℕ → ℝ) :
    clockResidual t (clockCons x η) = clockCons (x - t) η := by
  rw [clockResidual, clockSuffix_clockCons]
  rfl

theorem measurable_clockResidual_joint :
    Measurable (fun z : ℝ × (ℕ → ℝ) => clockResidual z.1 z.2) :=
  measurable_clockCons.comp
    ((((measurable_pi_apply 0).comp measurable_snd).sub measurable_fst).prodMk
      ((measurable_clockSuffix 1).comp measurable_snd))

theorem measurable_clockResidual (t : ℝ) : Measurable (clockResidual t) :=
  measurable_clockResidual_joint.comp (measurable_const.prodMk measurable_id)

theorem exponentialClocks_residual_lintegral {t : ℝ} (ht : 0 ≤ t)
    (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ in {ξ | t < ξ 0}, f (clockResidual t ξ) ∂exponentialClocks) =
      ENNReal.ofReal (Real.exp (-t)) * ∫⁻ ξ, f ξ ∂exponentialClocks := by
  let E : Set (ℕ → ℝ) := {ξ | t < ξ 0}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_pi_apply 0)
  let H : (ℕ → ℝ) → ℝ≥0∞ := E.indicator (fun ξ => f (clockResidual t ξ))
  have hH : Measurable H := (hf.comp (measurable_clockResidual t)).indicator hE
  let G : ℝ → ℝ≥0∞ := fun x => ∫⁻ η, f (clockCons x η) ∂exponentialClocks
  have hG : Measurable G := (hf.comp measurable_clockCons).lintegral_prod_right'
  calc
    _ = ∫⁻ ξ, H ξ ∂exponentialClocks := (lintegral_indicator hE _).symm
    _ = ∫⁻ x, ∫⁻ η, H (clockCons x η) ∂exponentialClocks ∂expMeasure 1 :=
      exponentialClocks_lintegral_cons H hH
    _ = ∫⁻ x in Ioi t, G (x - t) ∂expMeasure 1 := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro x
      by_cases hx : t < x
      · simp [H, E, Set.indicator, clockCons, clockResidual_cons, hx, G]
      · simp [H, E, Set.indicator, clockCons, hx]
    _ = ENNReal.ofReal (Real.exp (-t)) * ∫⁻ x, G x ∂expMeasure 1 :=
      unitExp_residual_lintegral ht G hG
    _ = _ := congrArg (fun a => ENNReal.ofReal (Real.exp (-t)) * a)
      (exponentialClocks_lintegral_cons f hf).symm

theorem exponentialClocks_residual_law {t : ℝ} (ht : 0 ≤ t) :
    (exponentialClocks.restrict {ξ | t < ξ 0}).map (clockResidual t) =
      ENNReal.ofReal (Real.exp (-t)) • exponentialClocks := by
  apply Measure.ext
  intro B hB
  have hf : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hB
  have h := exponentialClocks_residual_lintegral ht _ hf
  rw [← lintegral_map hf (measurable_clockResidual t)] at h
  simpa only [lintegral_indicator_const hB, one_mul, Measure.smul_apply, smul_eq_mul] using h

theorem exponentialClocks_residual_event {t : ℝ} (ht : 0 ≤ t) (B : Set (ℕ → ℝ))
    (hB : MeasurableSet B) :
    exponentialClocks {ξ | t < ξ 0 ∧ clockResidual t ξ ∈ B} =
      ENNReal.ofReal (Real.exp (-t)) * exponentialClocks B := by
  have h := congrArg (fun μ : Measure (ℕ → ℝ) => μ B) (exponentialClocks_residual_law ht)
  dsimp only at h
  rw [Measure.map_apply (measurable_clockResidual t) hB,
    Measure.restrict_apply (hB.preimage (measurable_clockResidual t)),
    Measure.smul_apply, smul_eq_mul] at h
  simpa only [preimage, inter_def, mem_setOf_eq, and_comm] using h

theorem exponentialClocks_residual_kernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : Ω → ℝ) (hh : ∀ ω, 0 ≤ h ω) (f : Ω → (ℕ → ℝ) → ℝ≥0∞)
    (hf : ∀ ω, Measurable (f ω)) :
    (∫⁻ ω, ∫⁻ ξ in {ξ | h ω < ξ 0}, f ω (clockResidual (h ω) ξ) ∂exponentialClocks ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-h ω)) * (∫⁻ ξ, f ω ξ ∂exponentialClocks) ∂μ := by
  apply lintegral_congr
  intro ω
  exact exponentialClocks_residual_lintegral (hh ω) (f ω) (hf ω)

end ProbabilityPowering

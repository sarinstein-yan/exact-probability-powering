import ProbabilityPowering.SimplexGeometry

set_option autoImplicit false

/-! # Head/tail Tonelli identities for finite real vectors -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem continuous_finCons (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

theorem lintegral_fin_cons (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi (fun _ : Fin (n + 1) => μ)) =
      ∫⁻ a, ∫⁻ u, f (Fin.cons a u) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm).lintegral_comp hf
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Equiv.coe_fn_mk] at h
  rw [← h]
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) :=
    hf.comp (continuous_finCons n).measurable
  exact lintegral_prod _ hm.aemeasurable

theorem nonnegativeOrthant_cons_iff (n : ℕ) (a : ℝ) (u : Fin n → ℝ) :
    Fin.cons a u ∈ nonnegativeOrthant (n + 1) ↔ 0 ≤ a ∧ u ∈ nonnegativeOrthant n := by
  simp [nonnegativeOrthant, Fin.forall_fin_succ]

theorem lintegral_nonnegativeOrthant_cons (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in nonnegativeOrthant (n + 1), f x) =
      ∫⁻ a : ℝ in Ici 0, ∫⁻ u in nonnegativeOrthant n, f (Fin.cons a u) := by
  rw [← lintegral_indicator (measurableSet_nonnegativeOrthant (n + 1))]
  change (∫⁻ x, (nonnegativeOrthant (n + 1)).indicator f x
    ∂Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))) = _
  rw [lintegral_fin_cons n volume _ (hf.indicator (measurableSet_nonnegativeOrthant (n + 1)))]
  have he (a : ℝ) : (fun u : Fin n → ℝ => (nonnegativeOrthant (n + 1)).indicator f (Fin.cons a u)) =
      (nonnegativeOrthant n).indicator (fun u => (Ici (0 : ℝ)).indicator
        (fun a => f (Fin.cons a u)) a) := by
    funext u
    simp only [Set.indicator_apply, nonnegativeOrthant_cons_iff, mem_Ici]
    split_ifs <;> simp_all
  simp_rw [he, lintegral_indicator (measurableSet_nonnegativeOrthant n)]
  rw [← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro a
  by_cases ha : 0 ≤ a
  · simp only [Set.indicator_of_mem (show a ∈ Ici (0 : ℝ) from ha)]
    rfl
  · simp only [Set.indicator_of_notMem (show a ∉ Ici (0 : ℝ) from ha), lintegral_zero]

end ProbabilityPowering

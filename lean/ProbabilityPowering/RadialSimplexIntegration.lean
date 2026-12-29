import ProbabilityPowering.FiniteVectorIntegration

set_option autoImplicit false

/-! # Radial/simplex integration of the nonnegative orthant

Tonelli, translation invariance and a finite-dimensional scaling identity
give the complete measure-change formula, including closed simplex faces.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem measurePreserving_simplexShear (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => (p.1, (∑ i, p.1 i) + p.2))
      ((volume : Measure (Fin n → ℝ)).prod volume)
      ((volume : Measure (Fin n → ℝ)).prod volume) := by
  apply (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product
    (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
    (g := fun u a => (∑ i, u i) + a)
  · fun_prop
  · exact Eventually.of_forall (fun u => map_add_left_eq_self volume (∑ i, u i))

theorem lintegral_orthant_radial_sections (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in nonnegativeOrthant (n + 1), f x) =
      ∫⁻ r : ℝ in Ioi 0, ∫⁻ u in simplexSection n r, f (Fin.cons (r - ∑ i, u i) u) := by
  let S : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ nonnegativeOrthant n ∧ ∑ i, p.1 i ≤ p.2}
  let g : ((Fin n → ℝ) × ℝ) → ℝ≥0∞ := fun p => f (Fin.cons (p.2 - ∑ i, p.1 i) p.1)
  have hS : MeasurableSet S := (measurableSet_nonnegativeOrthant n).preimage measurable_fst |>.inter
    (measurableSet_le (show Measurable (fun p : (Fin n → ℝ) × ℝ => ∑ i, p.1 i) by fun_prop) measurable_snd)
  have hg : Measurable g := hf.comp ((continuous_finCons n).measurable.comp
    ((show Measurable (fun p : (Fin n → ℝ) × ℝ => p.2 - ∑ i, p.1 i) by fun_prop).prodMk measurable_fst))
  have hpre : (fun p : (Fin n → ℝ) × ℝ => (p.1, (∑ i, p.1 i) + p.2)) ⁻¹' S =
      nonnegativeOrthant n ×ˢ Ici 0 := by
    ext p
    simp [S, le_add_iff_nonneg_right]
  have hshear := (measurePreserving_simplexShear n).setLIntegral_comp_preimage hS hg
  rw [hpre] at hshear
  have hswap := lintegral_prod_symm (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure ℝ))
    (S.indicator g) (hg.indicator hS).aemeasurable
  rw [lintegral_indicator hS] at hswap
  have hinner (r : ℝ) : (∫⁻ u : Fin n → ℝ, S.indicator g (u, r)) =
      ∫⁻ u in simplexSection n r, f (Fin.cons (r - ∑ i, u i) u) := by
    change (∫⁻ u : Fin n → ℝ, (simplexSection n r).indicator
      (fun u => f (Fin.cons (r - ∑ i, u i) u)) u) = _
    exact lintegral_indicator (measurableSet_simplexSection n r) _
  calc
    _ = ∫⁻ a : ℝ in Ici 0, ∫⁻ u in nonnegativeOrthant n, f (Fin.cons a u) :=
      lintegral_nonnegativeOrthant_cons n f hf
    _ = ∫⁻ u in nonnegativeOrthant n, ∫⁻ a : ℝ in Ici 0, f (Fin.cons a u) := by
      exact lintegral_lintegral_swap (hf.comp (continuous_finCons n).measurable).aemeasurable
    _ = ∫⁻ p : (Fin n → ℝ) × ℝ in nonnegativeOrthant n ×ˢ Ici 0,
        f (Fin.cons p.2 p.1) ∂(volume : Measure (Fin n → ℝ)).prod volume := by
      rw [← Measure.prod_restrict]
      have hm : Measurable (fun p : (Fin n → ℝ) × ℝ => f (Fin.cons p.2 p.1)) :=
        hf.comp ((continuous_finCons n).measurable.comp measurable_swap)
      exact (lintegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ p : (Fin n → ℝ) × ℝ in S, g p ∂(volume : Measure (Fin n → ℝ)).prod volume := by
      simpa only [g, add_sub_cancel_left] using hshear
    _ = ∫⁻ r : ℝ, ∫⁻ u : Fin n → ℝ, S.indicator g (u, r) := hswap
    _ = ∫⁻ r : ℝ in Ici 0, ∫⁻ u in simplexSection n r, f (Fin.cons (r - ∑ i, u i) u) := by
      simp_rw [hinner]
      rw [← lintegral_indicator measurableSet_Ici]
      apply lintegral_congr
      intro r
      by_cases hr : 0 ≤ r
      · rw [Set.indicator_of_mem (show r ∈ Ici (0 : ℝ) from hr)]
      · rw [Set.indicator_of_notMem (show r ∉ Ici (0 : ℝ) from hr),
          simplexSection_eq_empty_of_neg n (lt_of_not_ge hr)]
        simp
    _ = _ := by rw [← restrict_Ioi_eq_restrict_Ici]

theorem radial_simplex_cons (n : ℕ) (r : ℝ) (u : Fin n → ℝ) :
    Fin.cons (r - ∑ i, (r • u) i) (r • u) = r • simplexVector n u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, simplexVector, ← Finset.mul_sum]
    ring
  · simp [simplexVector]

theorem lintegral_orthant_radial_simplex (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in nonnegativeOrthant (n + 1), f x) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ n) *
        ∫⁻ u in unitSimplex n, f (r • simplexVector n u) := by
  rw [lintegral_orthant_radial_sections n f hf]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hm : Measurable (fun u : Fin n → ℝ => f (Fin.cons (r - ∑ i, u i) u)) :=
    hf.comp ((continuous_finCons n).measurable.comp
      ((show Measurable (fun u : Fin n → ℝ => r - ∑ i, u i) by fun_prop).prodMk measurable_id))
  rw [lintegral_simplexSection_scale n r hr _ hm]
  simp_rw [radial_simplex_cons]

end ProbabilityPowering

import ProbabilityPowering.WeibullProductRepresentation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Prod

set_option autoImplicit false

/-! # Closed simplex coordinates and radial sections

The residual coordinate is placed first. All boundary faces are included;
no unproved boundary-null claim is needed in the scaling formula.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def nonnegativeOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

def simplexSection (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r}

def unitSimplex (n : ℕ) : Set (Fin n → ℝ) := simplexSection n 1

def simplexVector (n : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, u i) u

theorem measurableSet_nonnegativeOrthant (n : ℕ) : MeasurableSet (nonnegativeOrthant n) := by
  have he : nonnegativeOrthant n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
    ext x
    simp [nonnegativeOrthant]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (measurable_pi_apply i))

theorem measurableSet_simplexSection (n : ℕ) (r : ℝ) : MeasurableSet (simplexSection n r) := by
  exact (measurableSet_nonnegativeOrthant n).inter
    (measurableSet_le (show Measurable (fun u : Fin n → ℝ => ∑ i, u i) by fun_prop) measurable_const)

theorem measurableSet_unitSimplex (n : ℕ) : MeasurableSet (unitSimplex n) :=
  measurableSet_simplexSection n 1

theorem continuous_simplexVector (n : ℕ) : Continuous (simplexVector n) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun u : Fin n → ℝ => 1 - ∑ i, u i)
    fun_prop
  · change Continuous (fun u : Fin n → ℝ => u j)
    exact continuous_apply j

theorem simplexVector_sum (n : ℕ) (u : Fin n → ℝ) : ∑ i, simplexVector n u i = 1 := by
  simp [simplexVector, Fin.sum_univ_succ]

theorem simplexVector_nonneg {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ unitSimplex n) :
    ∀ i, 0 ≤ simplexVector n u i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact sub_nonneg.mpr hu.2
  · exact hu.1 j

theorem simplexSection_eq_empty_of_neg (n : ℕ) {r : ℝ} (hr : r < 0) :
    simplexSection n r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact (not_le_of_gt hr) ((Finset.sum_nonneg (fun i _ => hu.1 i)).trans hu.2)

theorem simplexSection_preimage_smul (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (fun u : Fin n → ℝ => r • u) ⁻¹' simplexSection n r = unitSimplex n := by
  ext u
  change ((∀ i, 0 ≤ r * u i) ∧ ∑ i, r * u i ≤ r) ↔ _
  rw [← Finset.mul_sum]
  nth_rw 3 [show r = r * 1 by ring]
  rw [mul_le_mul_iff_right₀ hr]
  simp only [mul_nonneg_iff_of_pos_left hr]
  rfl

theorem unitSimplex_preimage_inv_smul (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (fun u : Fin n → ℝ => r⁻¹ • u) ⁻¹' unitSimplex n = simplexSection n r := by
  ext u
  change ((∀ i, 0 ≤ r⁻¹ * u i) ∧ ∑ i, r⁻¹ * u i ≤ 1) ↔ _
  rw [← Finset.mul_sum]
  simp only [mul_nonneg_iff_of_pos_left (inv_pos.mpr hr)]
  rw [inv_mul_le_iff₀ hr, mul_one]
  rfl

theorem lintegral_simplexSection_scale (n : ℕ) (r : ℝ) (hr : 0 < r)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in simplexSection n r, f y) =
      ENNReal.ofReal (r ^ n) * ∫⁻ u in unitSimplex n, f (r • u) := by
  have hs : Measurable (fun u : Fin n → ℝ => r⁻¹ • u) := by fun_prop
  have h := setLIntegral_map (μ := (volume : Measure (Fin n → ℝ)))
    (measurableSet_unitSimplex n) (hf.comp (by fun_prop : Measurable (fun u => r • u))) hs
  rw [unitSimplex_preimage_inv_smul n r hr] at h
  have hm : Measure.map (fun u : Fin n → ℝ => r⁻¹ • u) volume =
      ENNReal.ofReal (r ^ n) • (volume : Measure (Fin n → ℝ)) := by
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')]
    simp [inv_pow, abs_of_nonneg (pow_nonneg hr.le n)]
  rw [hm, Measure.restrict_smul, lintegral_smul_measure] at h
  simpa only [Function.comp_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
    smul_eq_mul] using h.symm

end ProbabilityPowering

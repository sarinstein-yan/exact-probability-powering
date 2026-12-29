import ProbabilityPowering.ExponentialSimplexLaw

set_option autoImplicit false

/-! # Reconstruction and the full normalized exponential vector -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def normalizedExponentialVector (n : ℕ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => x i / exponentialRadius n x

def fullUniformSimplexLaw (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  (uniformSimplexLaw n).map (simplexVector n)

instance fullUniformSimplexLaw_isProbability (n : ℕ) : IsProbabilityMeasure (fullUniformSimplexLaw n) :=
  Measure.isProbabilityMeasure_map (continuous_simplexVector n).measurable.aemeasurable

theorem fullUniformSimplexLaw_support (n : ℕ) :
    ∀ᵐ u ∂fullUniformSimplexLaw n, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 := by
  have hs : MeasurableSet {u : Fin (n + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1} :=
    (measurableSet_nonnegativeOrthant (n + 1)).inter
      (measurableSet_eq_fun (by fun_prop) measurable_const)
  apply (ae_map_iff (continuous_simplexVector n).measurable.aemeasurable hs).mpr
  filter_upwards [uniformSimplexLaw_mem n] with u hu
  exact ⟨simplexVector_nonneg hu, simplexVector_sum n u⟩

theorem measurable_normalizedExponentialVector (n : ℕ) : Measurable (normalizedExponentialVector n) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).div (measurable_exponentialRadius n)

theorem normalizedExponentialVector_ae_eq (n : ℕ) :
    normalizedExponentialVector n =ᵐ[finiteUnitExponentialLaw (n + 1)]
      (fun x => simplexVector n (exponentialSimplexCoords n x)) := by
  filter_upwards [exponentialRadius_positive n] with x hx
  exact normalizedExponentialVector_eq_simplex n x hx.ne'

theorem normalizedExponentialVector_law (n : ℕ) :
    (finiteUnitExponentialLaw (n + 1)).map (normalizedExponentialVector n) = fullUniformSimplexLaw n := by
  rw [Measure.map_congr (normalizedExponentialVector_ae_eq n), fullUniformSimplexLaw,
    ← exponentialSimplexCoords_law n,
    Measure.map_map (continuous_simplexVector n).measurable (measurable_exponentialSimplexCoords n)]
  rfl

theorem exponentialRadius_normalized_indep (n : ℕ) :
    IndepFun (exponentialRadius n) (normalizedExponentialVector n) (finiteUnitExponentialLaw (n + 1)) := by
  have h := (exponentialRadius_simplex_indep n).comp measurable_id (continuous_simplexVector n).measurable
  exact h.congr EventuallyEq.rfl (normalizedExponentialVector_ae_eq n).symm

theorem exponentialVector_reconstruct (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : exponentialRadius n x ≠ 0) :
    exponentialRadius n x • simplexVector n (exponentialSimplexCoords n x) = x := by
  rw [← normalizedExponentialVector_eq_simplex n x hx]
  funext i
  change exponentialRadius n x * (x i / exponentialRadius n x) = x i
  field_simp

theorem gamma_simplex_reconstruction_law (n : ℕ) :
    ((gammaMeasure ((n : ℝ) + 1) 1).prod (uniformSimplexLaw n)).map
      (fun p => p.1 • simplexVector n p.2) = finiteUnitExponentialLaw (n + 1) := by
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 • simplexVector n p.2) :=
    (continuous_fst.smul ((continuous_simplexVector n).comp continuous_snd)).measurable
  rw [← exponentialRadius_simplex_jointLaw n,
    Measure.map_map hm ((measurable_exponentialRadius n).prodMk (measurable_exponentialSimplexCoords n))]
  have he : (fun x => exponentialRadius n x • simplexVector n (exponentialSimplexCoords n x)) =ᵐ[
      finiteUnitExponentialLaw (n + 1)] id := by
    filter_upwards [exponentialRadius_positive n] with x hx
    exact exponentialVector_reconstruct n x hx.ne'
  change (finiteUnitExponentialLaw (n + 1)).map
    (fun x => exponentialRadius n x • simplexVector n (exponentialSimplexCoords n x)) = _
  rw [Measure.map_congr he, Measure.map_id]

theorem gamma_nat_positive (n : ℕ) : ∀ᵐ r ∂gammaMeasure ((n : ℝ) + 1) 1, 0 < r := by
  rw [← exponentialRadius_law n]
  exact (ae_map_iff (measurable_exponentialRadius n).aemeasurable measurableSet_Ioi).mpr
    (exponentialRadius_positive n)

end ProbabilityPowering

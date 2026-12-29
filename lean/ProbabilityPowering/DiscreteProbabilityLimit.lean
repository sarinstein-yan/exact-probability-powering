import ProbabilityPowering.IntersectionPoissonMass
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.ConditionalProbability

set_option autoImplicit false

/-! # From every discrete point mass to full weak convergence

Conditioning is implemented as a normalized restricted measure. At a null
event only, a fixed Dirac fallback keeps the object a probability measure;
no assertion identifies that fallback with conditioning on a null event.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem nat_probability_tendsto_of_singletons
    (μ : ℕ → ProbabilityMeasure ℕ) (ν : ProbabilityMeasure ℕ)
    (h : ∀ j, Tendsto (fun n => (μ n : Measure ℕ).real {j}) atTop
      (𝓝 ((ν : Measure ℕ).real {j}))) : Tendsto μ atTop (𝓝 ν) := by
  have hs : IsPiSystem (Set.range (fun j : ℕ => ({j} : Set ℕ))) := by
    rintro s ⟨a, rfl⟩ t ⟨b, rfl⟩ ⟨c, hca, hcb⟩
    simp only [Set.mem_singleton_iff] at hca hcb
    have hab : a = b := hca.symm.trans hcb
    change {a} ∩ {b} ∈ Set.range (fun j : ℕ => ({j} : Set ℕ))
    rw [hab, Set.inter_self]
    exact Set.mem_range_self b
  apply hs.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro s ⟨j, rfl⟩
    exact measurableSet_singleton j
  · intro u _ j hju
    refine ⟨{j}, Set.mem_range_self j, ?_, Set.singleton_subset_iff.mpr hju⟩
    exact (isOpen_discrete ({j} : Set ℕ)).mem_nhds (Set.mem_singleton j)
  · rintro s ⟨j, rfl⟩
    apply NNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.coeFn_def, ENNReal.coe_toNNReal_eq_toReal, measureReal_def] using h j

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def conditionalNatLaw (E : Set Ω) (Z : Ω → ℕ) (hZ : Measurable Z) : ProbabilityMeasure ℕ :=
  if h : μ E = 0 then ⟨Measure.dirac 0, inferInstance⟩ else
    ⟨(ProbabilityTheory.cond μ E).map Z, by
      letI := cond_isProbabilityMeasure (μ := μ) h
      exact Measure.isProbabilityMeasure_map hZ.aemeasurable⟩

theorem conditionalNatLaw_real_singleton (E : Set Ω) (hE : MeasurableSet E)
    (Z : Ω → ℕ) (hZ : Measurable Z) (hpos : μ E ≠ 0) (j : ℕ) :
    (conditionalNatLaw μ E Z hZ : Measure ℕ).real {j} =
      μ.real (E ∩ {ω | Z ω = j}) / μ.real E := by
  rw [conditionalNatLaw, dif_neg hpos]
  change ((ProbabilityTheory.cond μ E).map Z {j}).toReal = _
  rw [Measure.map_apply hZ (measurableSet_singleton j), ProbabilityTheory.cond_apply hE]
  change ((μ E)⁻¹ * μ (E ∩ {ω | Z ω = j})).toReal = _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def,
    div_eq_mul_inv, mul_comm]

end ProbabilityPowering

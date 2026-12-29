import ProbabilityPowering.CFTPEvents
import Mathlib.Data.List.GetD

set_option autoImplicit false

/-! # An IID stream law is determined by its finite prefix laws -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory
open scoped Classical ENNReal

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

theorem eq_iidStream_of_samples_law (r : PMF α) (μ : Measure (ℕ → α))
    (hμ : ∀ n, μ.map (fun ω => samples ω n) = (iidList r n).toMeasure) :
    μ = iidStream r := by
  apply Measure.eq_infinitePi
  intro s t ht
  obtain ⟨a, _⟩ := r.support_nonempty
  let N := s.sup id + 1
  let S : Set (List α) := {xs | ∀ i ∈ s, xs.getD i a ∈ t i}
  have hN : ∀ i ∈ s, i < N := by
    intro i hi
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
    dsimp [N]
    omega
  have heq : Set.pi (s : Set ℕ) t = (fun ω : ℕ → α => samples ω N) ⁻¹' S := by
    ext ω
    have hget : ∀ i ∈ s, (samples ω N).getD i a = ω i := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hN i hi)]
      exact samples_getElem ω N i (hN i hi)
    simp only [Set.mem_pi, Set.mem_preimage, Finset.mem_coe]
    change (∀ i ∈ s, ω i ∈ t i) ↔ ∀ i ∈ s, (samples ω N).getD i a ∈ t i
    constructor
    · intro h i hi
      simpa only [hget i hi] using h i hi
    · intro h i hi
      simpa only [hget i hi] using h i hi
  calc
    μ (Set.pi (s : Set ℕ) t) = (μ.map (fun ω => samples ω N)) S := by
      rw [Measure.map_apply (measurable_samples_top N) MeasurableSpace.measurableSet_top, heq]
    _ = (iidList r N).toMeasure S := congrArg (fun ν : Measure (List α) => ν S) (hμ N)
    _ = iidStream r (Set.pi (s : Set ℕ) t) := by
      rw [← iidStream_samples_law r N,
        Measure.map_apply (measurable_samples_top N) MeasurableSpace.measurableSet_top, heq]
    _ = ∏ i ∈ s, r.toMeasure (t i) :=
      Measure.infinitePi_pi _ (fun i _ => ht i)

end ProbabilityPowering

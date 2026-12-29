import ProbabilityPowering.PoissonCounts
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

/-! # Independence of a selected group of count coordinates and its complement -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*}

theorem infinitePi_restrict_indep_compl (μ : α → Measure ℕ) [∀ a, IsProbabilityMeasure (μ a)]
    (S : Set α) :
    IndepFun (S.restrict : (α → ℕ) → S → ℕ)
      (Sᶜ.restrict : (α → ℕ) → ↥(Sᶜ) → ℕ) (Measure.infinitePi μ) := by
  let m : α → MeasurableSpace (α → ℕ) := fun a => MeasurableSpace.comap (fun c => c a) inferInstance
  have hi : iIndep m (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hm : ∀ a, m a ≤ (inferInstance : MeasurableSpace (α → ℕ)) := fun a => (measurable_pi_apply a).comap_le
  have hd := indep_iSup_of_disjoint hm hi (S := S) (T := Sᶜ) disjoint_compl_right
  change Indep (MeasurableSpace.comap S.restrict inferInstance)
    (MeasurableSpace.comap Sᶜ.restrict inferInstance) (Measure.infinitePi μ)
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, Set.restrict_apply, iSup_subtype, m] using hd

theorem infinitePi_restrict_inter (μ : α → Measure ℕ) [∀ a, IsProbabilityMeasure (μ a)]
    (S : Set α) (A : Set (S → ℕ)) (B : Set (↥(Sᶜ) → ℕ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measure.infinitePi μ (S.restrict ⁻¹' A ∩ Sᶜ.restrict ⁻¹' B) =
      Measure.infinitePi (fun a : S => μ a) A *
        Measure.infinitePi (fun a : ↥(Sᶜ) => μ a) B := by
  rw [(infinitePi_restrict_indep_compl μ S).measure_inter_preimage_eq_mul A B hA hB]
  congr 1
  · rw [← Measure.infinitePi_map_restrict' μ (I := S), Measure.map_apply (measurable_restrict S) hA]
  · rw [← Measure.infinitePi_map_restrict' μ (I := Sᶜ), Measure.map_apply (measurable_restrict Sᶜ) hB]

theorem poissonCounts_restrict_law (rate : α → ℝ≥0) (t : ℝ≥0) (S : Set α) :
    (poissonCountsLaw rate t).map S.restrict = poissonCountsLaw (fun a : S => rate a) t :=
  Measure.infinitePi_map_restrict' _

end ProbabilityPowering

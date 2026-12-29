import ProbabilityPowering.ClockSplit
import Mathlib.MeasureTheory.Constructions.Cylinders

set_option autoImplicit false

/-! # Independence of full paths from all finite-coordinate restrictions -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped ENNReal Classical

theorem iIndepFun_of_finite_restrictions {Ω ι T β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → T → β) (hX : ∀ i, Measurable (X i))
    (hfin : ∀ s : Finset T, iIndepFun (fun i ω => s.restrict (X i ω)) μ) :
    iIndepFun X μ := by
  let π : ι → Set (Set Ω) := fun i =>
    Set.preimage (X i) '' measurableCylinders (fun _ : T => β)
  let m : ι → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) inferInstance
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) := fun i => (hX i).comap_le
  have hπ : ∀ i, IsPiSystem (π i) := fun i =>
    (isPiSystem_measurableCylinders (α := fun _ : T => β)).comap (X i)
  have hgen : ∀ i, m i = MeasurableSpace.generateFrom (π i) := by
    intro i
    dsimp only [m, π]
    rw [← generateFrom_measurableCylinders (α := fun _ : T => β), MeasurableSpace.comap_generateFrom]
  have hind : iIndepSets π μ := by
    apply (iIndepSets_iff π μ).mpr
    intro I f hf
    have hex : ∀ i, ∃ (S : Finset T) (A : Set (S → β)), MeasurableSet A ∧
        (i ∈ I → f i = (X i) ⁻¹' cylinder S A) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨C, hC, he⟩ := hf i hi
        obtain ⟨S, A, hA, hCA⟩ := (mem_measurableCylinders C).mp hC
        refine ⟨S, A, hA, fun _ => ?_⟩
        rw [hCA] at he
        exact he.symm
      · exact ⟨∅, univ, MeasurableSet.univ, fun h => False.elim (hi h)⟩
    choose S A hA hE using hex
    let K : Finset T := I.biUnion S
    have hsub (i : ι) (hi : i ∈ I) : S i ⊆ K := by
      intro r hr
      exact Finset.mem_biUnion.mpr ⟨i, hi, hr⟩
    let G : ι → Set (K → β) := fun i => if hi : i ∈ I then
      (Finset.restrict₂ (π := fun _ : T => β) (hsub i hi)) ⁻¹' A i else univ
    have hG : ∀ i, MeasurableSet (G i) := by
      intro i
      dsimp only [G]
      split_ifs with hi
      · exact (hA i).preimage (Finset.measurable_restrict₂ (hsub i hi))
      · exact MeasurableSet.univ
    have he (i : ι) (hi : i ∈ I) :
        (fun ω => K.restrict (X i ω)) ⁻¹' G i = f i := by
      rw [hE i hi]
      dsimp only [G]
      rw [dif_pos hi]
      rfl
    calc
      μ (⋂ i ∈ I, f i) = μ (⋂ i ∈ I, (fun ω => K.restrict (X i ω)) ⁻¹' G i) := by
        apply congrArg μ
        apply Set.iInter_congr
        intro i
        apply Set.iInter_congr
        intro hi
        exact (he i hi).symm
      _ = ∏ i ∈ I, μ ((fun ω => K.restrict (X i ω)) ⁻¹' G i) :=
        (hfin K).measure_inter_preimage_eq_mul I (sets := G) (fun i _ => hG i)
      _ = ∏ i ∈ I, μ (f i) := Finset.prod_congr rfl (fun i hi => congrArg μ (he i hi))
  rw [iIndepFun_iff_iIndep]
  exact iIndepSets.iIndep hle π hπ hgen hind

theorem iIndepFun_groups_indep {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) (X : ι → Ω → β) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (S : Set ι) :
    IndepFun (fun ω => fun i : S => X i ω)
      (fun ω => fun i : ↥(Sᶜ) => X i ω) μ := by
  let m : ι → MeasurableSpace Ω := fun i => MeasurableSpace.comap (X i) inferInstance
  have hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) := fun i => (hX i).comap_le
  have hi' : iIndep m μ := hi
  have hd := indep_iSup_of_disjoint hm hi'
    (S := S) (T := Sᶜ) disjoint_compl_right
  change Indep (MeasurableSpace.comap (fun ω => fun i : S => X i ω) inferInstance)
    (MeasurableSpace.comap (fun ω => fun i : ↥(Sᶜ) => X i ω) inferInstance) μ
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, iSup_subtype, m] using hd

end ProbabilityPowering

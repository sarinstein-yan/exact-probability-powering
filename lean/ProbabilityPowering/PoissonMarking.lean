import ProbabilityPowering.FinitePoissonMarking

set_option autoImplicit false

/-!
# Marking the common clock by an arbitrary countable source

Every finite family of original label counts is retained exactly by a finite
categorical projection. The proved finite marking formula then identifies
all finite boxes and hence the full product law of the marked counts.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

theorem sourceRates_lumped_some (p : PMF α) (s : Finset α) (a : {a // a ∈ s}) :
    sourceRates (p.map (lumpLabel s)) (some a) = sourceRates p a := by
  apply Subtype.ext
  change (p.map (lumpLabel s) (some a)).toReal = (p a).toReal
  rw [lumped_source_some]

theorem markedCountLaw_box (p : PMF α) (t : ℝ≥0) (s : Finset α) (u : α → Set ℕ)
    (hu : ∀ a, MeasurableSet (u a)) :
    (markedCountLaw p t).toMeasure (Set.pi (s : Set α) u) =
      ∏ a ∈ s, poissonMeasure (sourceRates p a * t) (u a) := by
  let q := p.map (lumpLabel s)
  let r : (α → ℕ) → ({a // a ∈ s} → ℕ) := fun n a => n a
  let v : (Option {a // a ∈ s} → ℕ) → ({a // a ∈ s} → ℕ) := fun n a => n (some a)
  let C : Set ({a // a ∈ s} → ℕ) := Set.univ.pi (fun a => u a)
  let U : Option {a // a ∈ s} → Set ℕ := fun a =>
    match a with
    | none => Set.univ
    | some a => u a
  have hr : Measurable r := measurable_pi_lambda _ (fun a => measurable_pi_apply a.val)
  have hv : Measurable v := measurable_pi_lambda _ (fun a => measurable_pi_apply (some a))
  have hC : MeasurableSet C := MeasurableSet.pi Set.countable_univ (fun a _ => hu a)
  have hU : ∀ a, MeasurableSet (U a) := by
    intro a
    cases a with
    | none => exact MeasurableSet.univ
    | some a => exact hu a
  have he : Set.pi (s : Set α) u = r ⁻¹' C := by
    ext n
    simp only [r, C, Set.mem_pi, Set.mem_preimage, Set.mem_univ, forall_const,
      Subtype.forall, Finset.mem_coe]
  have he' : v ⁻¹' C = Set.univ.pi U := by
    ext n
    simp [v, C, U, Set.mem_pi, Option.forall]
  calc
    (markedCountLaw p t).toMeasure (Set.pi (s : Set α) u) =
        ((markedCountLaw p t).map r).toMeasure C := by
      rw [PMF.toMeasure_map_apply r _ C hr hC, he]
    _ = ((markedCountLaw q t).map v).toMeasure C := by
      rw [markedCountLaw_finite_projection p s t]
    _ = (markedCountLaw q t).toMeasure (v ⁻¹' C) :=
      PMF.toMeasure_map_apply v _ C hv hC
    _ = poissonCountsLaw (sourceRates q) t (Set.univ.pi U) := by
      rw [markedCountLaw_eq_poissonCounts_finite, he']
    _ = ∏ a, poissonMeasure (sourceRates q a * t) (U a) := by
      rw [poissonCountsLaw, Measure.infinitePi_pi_univ _ hU, tprod_fintype]
    _ = ∏ a : {a // a ∈ s}, poissonMeasure (sourceRates p a * t) (u a) := by
      rw [Fintype.prod_option]
      simp only [U, measure_univ, one_mul]
      apply Finset.prod_congr rfl
      intro a ha
      rw [sourceRates_lumped_some]
    _ = _ := Finset.prod_coe_sort s (fun a => poissonMeasure (sourceRates p a * t) (u a))

theorem markedCountLaw_eq_poissonCounts (p : PMF α) (t : ℝ≥0) :
    (markedCountLaw p t).toMeasure = poissonCountsLaw (sourceRates p) t := by
  apply Measure.eq_infinitePi
  exact fun s u hu => markedCountLaw_box p t s u hu

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem clockedOracle_labelCounts_poisson (p : PMF α) (t : ℝ≥0) :
    (clockedOracleLaw p).map (clockLabelCounts t) = poissonCountsLaw (sourceRates p) t := by
  rw [clockedOracle_labelCounts_law, markedCountLaw_eq_poissonCounts]

theorem clockedCollision_survival_poissonCounts (p : PMF α) (k : ℕ) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} =
      poissonCountsLaw (sourceRates p) t (poissonNoCollision k) := by
  rw [clockedCollision_survival_marked_law, markedCountLaw_eq_poissonCounts]

theorem clockedCollision_survival_product (p : PMF α) (k : ℕ) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} =
      ∏' a, ENNReal.ofReal (collisionPhi k (mass p a * t)) := by
  rw [clockedCollision_survival_poissonCounts, poissonCounts_noCollision_product]
  rfl

theorem clockedCollision_survival_bounds (p : PMF α) {k : ℕ} (hk : 0 < k) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-((collisionScale p k * t) ^ k / (k.factorial : ℝ)))) ≤
        clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} ∧
      clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} ≤
        ENNReal.ofReal (collisionPhi k (collisionScale p k * t)) := by
  rw [clockedCollision_survival_poissonCounts]
  exact source_poissonCounts_bounds p t hk

end ProbabilityPowering

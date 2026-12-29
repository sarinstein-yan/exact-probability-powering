import ProbabilityPowering.ConditionalSubsetVector
import ProbabilityPowering.UniformSubsetContainment

set_option autoImplicit false

/-! # Exact binomial moments of an independent exchangeable intersection

The weighted integral over a size event is derived from finite counting and
the product measure. In particular, independence is not assumed after an
arbitrary conditioning operation.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance subsetIntersectionMeasurableSpace : MeasurableSpace (Finset α) := ⊤

def subsetVectorIntersection {m : ℕ} (s : Fin m → Finset α) : Finset α :=
  Finset.univ.filter (fun a => ∀ i, a ∈ s i)

theorem subset_subsetVectorIntersection_iff {m : ℕ}
    (u : Finset α) (s : Fin m → Finset α) :
    u ⊆ subsetVectorIntersection s ↔ ∀ i, u ⊆ s i := by
  simp only [Finset.subset_iff, subsetVectorIntersection, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h i x hx
    exact h hx i
  · intro h x hx i
    exact h i hx

theorem intersection_choose_eq_sum {m : ℕ} (s : Fin m → Finset α) (r : ℕ) :
    (Nat.choose (subsetVectorIntersection s).card r : ℝ≥0∞) =
      ∑ u ∈ (Finset.univ : Finset α).powersetCard r,
        if ∀ i, u ⊆ s i then 1 else 0 := by
  have he : ((Finset.univ : Finset α).powersetCard r).filter (fun u => ∀ i, u ⊆ s i) =
      (subsetVectorIntersection s).powersetCard r := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      subset_subsetVectorIntersection_iff]
    exact and_comm
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard]

omit [DecidableEq α] in
theorem independentSubsetVector_contains_sizes {m : ℕ} (p : Fin m → PMF (Finset α))
    (u : Finset α) (d : Fin m → ℕ) :
    independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i ∧ u ⊆ s i} =
      ∏ i, (p i).toOuterMeasure {s | s.card = d i ∧ u ⊆ s} := by
  have he : {s : Fin m → Finset α | ∀ i, (s i).card = d i ∧ u ⊆ s i} =
      Set.univ.pi (fun i => {s : Finset α | s.card = d i ∧ u ⊆ s}) := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const]
  rw [independentSubsetVectorMeasure, he, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  exact (p i).toMeasure_apply_eq_toOuterMeasure_apply (Set.to_countable _).measurableSet

theorem independentSubsetVector_contains_sizes_formula {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (u : Finset α) (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α) :
    independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i ∧ u ⊆ s i} =
      independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} *
        ∏ i, ((Nat.choose (d i) u.card : ℝ≥0∞) /
          (Nat.choose (Fintype.card α) u.card : ℝ≥0∞)) := by
  rw [independentSubsetVector_contains_sizes, independentSubsetVector_sizes]
  simp_rw [(hp _).containment_card_probability _ _ _ (hd _)]
  exact Finset.prod_mul_distrib

theorem independentSubsetVector_choose_size_integral {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α) (r : ℕ) :
    (∫⁻ s, (if ∀ i, (s i).card = d i then
      (Nat.choose (subsetVectorIntersection s).card r : ℝ≥0∞) else 0)
        ∂independentSubsetVectorMeasure p) =
      independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} *
        (Nat.choose (Fintype.card α) r : ℝ≥0∞) *
          ∏ i, ((Nat.choose (d i) r : ℝ≥0∞) / (Nat.choose (Fintype.card α) r : ℝ≥0∞)) := by
  have he (s : Fin m → Finset α) :
      (if ∀ i, (s i).card = d i then
        (Nat.choose (subsetVectorIntersection s).card r : ℝ≥0∞) else 0) =
      ∑ u ∈ (Finset.univ : Finset α).powersetCard r,
        ({s : Fin m → Finset α | ∀ i, (s i).card = d i ∧ u ⊆ s i}).indicator
          (fun _ => (1 : ℝ≥0∞)) s := by
    by_cases hs : ∀ i, (s i).card = d i
    · rw [if_pos hs, intersection_choose_eq_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [Set.indicator, Set.mem_setOf_eq, hs, true_and]
    · rw [if_neg hs]
      symm
      apply Finset.sum_eq_zero
      intro u _
      have hu : ¬∀ i, (s i).card = d i ∧ u ⊆ s i := fun h => hs (fun i => (h i).1)
      exact Set.indicator_of_notMem (show s ∉ {s : Fin m → Finset α |
        ∀ i, (s i).card = d i ∧ u ⊆ s i} from hu) _
  simp_rw [he]
  rw [lintegral_finset_sum _ (fun _ _ => measurable_of_countable _)]
  trans ∑ _u ∈ (Finset.univ : Finset α).powersetCard r,
    independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} *
      ∏ i, ((Nat.choose (d i) r : ℝ≥0∞) / (Nat.choose (Fintype.card α) r : ℝ≥0∞))
  · apply Finset.sum_congr rfl
    intro u hu
    rw [lintegral_indicator (Set.to_countable _).measurableSet, setLIntegral_const, one_mul,
      independentSubsetVector_contains_sizes_formula p hp u d hd,
      (Finset.mem_powersetCard.mp hu).2]
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
    ac_rfl

theorem independentSubsetVector_conditional_choose {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α) (r : ℕ)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫⁻ s, (if ∀ i, (s i).card = d i then
      (Nat.choose (subsetVectorIntersection s).card r : ℝ≥0∞) else 0)
        ∂independentSubsetVectorMeasure p) /
      independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} =
        (Nat.choose (Fintype.card α) r : ℝ≥0∞) *
          ∏ i, ((Nat.choose (d i) r : ℝ≥0∞) / (Nat.choose (Fintype.card α) r : ℝ≥0∞)) := by
  rw [independentSubsetVector_choose_size_integral p hp d hd r, mul_assoc, mul_comm,
    ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]

end ProbabilityPowering

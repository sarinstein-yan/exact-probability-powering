import ProbabilityPowering.BlockOccurrence

set_option autoImplicit false

/-! # Expected cardinalities of intersections of independent finite sets -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α β Ω : Type*}

theorem finset_card_eq_tsum_indicator (s : Finset α) :
    (s.card : ℝ≥0∞) = ∑' a, if a ∈ s then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := s)]
  · simp
  · intro a ha
    simp [ha]

section Cardinality

variable [Countable α] [MeasurableSpace Ω]

theorem lintegral_finset_card (μ : Measure Ω) (S : Ω → Finset α)
    (hS : ∀ a, MeasurableSet {ω | a ∈ S ω}) :
    (∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂μ) = ∑' a, μ {ω | a ∈ S ω} := by
  simp_rw [finset_card_eq_tsum_indicator]
  rw [lintegral_tsum (fun a =>
    (Measurable.ite (hS a) measurable_const measurable_const).aemeasurable)]
  apply tsum_congr
  intro a
  have he : (fun ω => if a ∈ S ω then (1 : ℝ≥0∞) else 0) =
      ({ω | a ∈ S ω} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    by_cases h : a ∈ S ω <;> simp [Set.indicator, h]
  rw [he, lintegral_indicator_const (hS a) 1, one_mul]

theorem measurable_finset_card (S : Ω → Finset α)
    (hS : ∀ a, MeasurableSet {ω | a ∈ S ω}) :
    Measurable (fun ω => ((S ω).card : ℝ≥0∞)) := by
  simp_rw [finset_card_eq_tsum_indicator]
  exact Measurable.ennreal_tsum (fun a => Measurable.ite (hS a) measurable_const measurable_const)

end Cardinality

/-- The index n means n+1 finite sets, so the intersection is anchored in the first one. -/
def iidSetIntersection (S : β → Finset α) (ω : ℕ → β) (n : ℕ) : Finset α :=
  (S (ω 0)).filter (fun a => ∀ i ∈ Finset.range (n + 1), a ∈ S (ω i))

theorem mem_iidSetIntersection (S : β → Finset α) (ω : ℕ → β) (n : ℕ) (a : α) :
    a ∈ iidSetIntersection S ω n ↔ ∀ i ∈ Finset.range (n + 1), a ∈ S (ω i) := by
  simp only [iidSetIntersection, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h 0 (by simp), h⟩⟩

theorem iidSetIntersection_event (S : β → Finset α) (n : ℕ) (a : α) :
    {ω | a ∈ iidSetIntersection S ω n} =
      Set.pi (Finset.range (n + 1) : Set ℕ) (fun _ => {b | a ∈ S b}) := by
  ext ω
  simp only [Set.mem_setOf_eq, mem_iidSetIntersection, Set.mem_pi, Finset.mem_coe]

variable [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

theorem measurableSet_iidSetIntersection (S : β → Finset α) (n : ℕ) (a : α) :
    MeasurableSet {ω | a ∈ iidSetIntersection S ω n} := by
  rw [iidSetIntersection_event]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ =>
    (Set.to_countable {b | a ∈ S b}).measurableSet)

theorem iidSetIntersection_probability (r : PMF β) (S : β → Finset α) (n : ℕ) (a : α) :
    iidStream r {ω | a ∈ iidSetIntersection S ω n} =
      (r.toMeasure {b | a ∈ S b}) ^ (n + 1) := by
  rw [iidSetIntersection_event, iidStream, Measure.infinitePi_pi]
  · simp
  · exact fun _ _ => (Set.to_countable {b | a ∈ S b}).measurableSet

variable [Countable α]

theorem iidSetIntersection_mean (r : PMF β) (S : β → Finset α) (n : ℕ) :
    (∫⁻ ω, ((iidSetIntersection S ω n).card : ℝ≥0∞) ∂iidStream r) =
      ∑' a, (r.toMeasure {b | a ∈ S b}) ^ (n + 1) := by
  rw [lintegral_finset_card (iidStream r) (fun ω => iidSetIntersection S ω n)
    (fun a => measurableSet_iidSetIntersection S n a)]
  exact tsum_congr (fun a => iidSetIntersection_probability r S n a)

end ProbabilityPowering

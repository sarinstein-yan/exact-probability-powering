import ProbabilityPowering.UniformExemptMembership
import Mathlib.Data.Nat.Choose.Cast

set_option autoImplicit false

/-! # Unconditional containment probabilities of exchangeable finite sets -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance containmentMeanMeasurable : MeasurableSpace (Finset α) := ⊤

theorem SubsetExchangeable.containment_probability_eq (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (u v : Finset α) (huv : u.card = v.card) :
    p.toMeasure {s | u ⊆ s} = p.toMeasure {s | v ⊆ s} := by
  obtain ⟨e, he⟩ := exists_perm_finsetCongr huv
  have h := congrArg (fun q : PMF (Finset α) => q.toMeasure {s | v ⊆ s}) (hp e)
  dsimp only at h
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    MeasurableSpace.measurableSet_top] at h
  have hpre : e.finsetCongr ⁻¹' {s : Finset α | v ⊆ s} = {s | u ⊆ s} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq, ← he, Equiv.finsetCongr_apply,
      Finset.map_subset_map]
  rw [hpre] at h
  exact h

theorem choose_card_eq_containment_sum (s : Finset α) (r : ℕ) :
    (Nat.choose s.card r : ℝ) = ∑ u ∈ (Finset.univ : Finset α).powersetCard r,
      ({t : Finset α | u ⊆ t}).indicator (fun _ => (1 : ℝ)) s := by
  have he : ((Finset.univ : Finset α).powersetCard r).filter (fun u => u ⊆ s) =
      s.powersetCard r := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact and_comm
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [← Finset.sum_filter, he]
  simp

theorem SubsetExchangeable.choose_integral (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (u : Finset α) :
    (∫ s, (Nat.choose s.card u.card : ℝ) ∂p.toMeasure) =
      (Nat.choose (Fintype.card α) u.card : ℝ) * p.toMeasure.real {s | u ⊆ s} := by
  simp_rw [choose_card_eq_containment_sum]
  rw [integral_finset_sum _ (fun v _ =>
    (integrable_const (1 : ℝ)).indicator MeasurableSpace.measurableSet_top)]
  simp_rw [integral_indicator_const (1 : ℝ) MeasurableSpace.measurableSet_top,
    smul_eq_mul, mul_one]
  trans ∑ _v ∈ (Finset.univ : Finset α).powersetCard u.card,
    p.toMeasure.real {s | u ⊆ s}
  · apply Finset.sum_congr rfl
    intro v hv
    exact congrArg ENNReal.toReal (hp.containment_probability_eq p v u
      (Finset.mem_powersetCard.mp hv).2)
  · simp

theorem SubsetExchangeable.containment_real (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (u : Finset α) :
    p.toMeasure.real {s | u ⊆ s} =
      (∫ s, (Nat.choose s.card u.card : ℝ) ∂p.toMeasure) /
        (Nat.choose (Fintype.card α) u.card : ℝ) := by
  rw [hp.choose_integral p u]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast
    (Nat.choose_pos (Finset.card_le_univ u)).ne')).symm

theorem SubsetExchangeable.pair_membership_real (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (a b : α) (hab : a ≠ b) :
    p.toMeasure.real {s | a ∈ s ∧ b ∈ s} =
      (∫ s, (s.card : ℝ) * ((s.card : ℝ) - 1) ∂p.toMeasure) /
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  have h := hp.containment_real p {a, b}
  have hc : ({a, b} : Finset α).card = 2 := by simp [hab]
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hc] at h
  simp_rw [Nat.cast_choose_two] at h
  rw [integral_div] at h
  rw [h]
  exact div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) _ _

end ProbabilityPowering

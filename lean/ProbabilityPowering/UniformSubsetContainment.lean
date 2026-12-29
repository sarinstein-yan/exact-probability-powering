import ProbabilityPowering.HypergeometricCard

set_option autoImplicit false

/-! # Containment probabilities for exchangeable subsets of prescribed size

All identities include impossible containment sizes. They will be used for
the exact conditional factorial moments, before taking any asymptotic limit.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory
open scoped ENNReal Classical

theorem choose_containment_ratio (N d r : ℕ) (hd : d ≤ N) (hr : r ≤ d) :
    (Nat.choose (N - r) (d - r) : ℝ≥0∞) / (Nat.choose N d : ℝ≥0∞) =
      (Nat.choose d r : ℝ≥0∞) / (Nat.choose N r : ℝ≥0∞) := by
  have hd0 : (Nat.choose N d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hd).ne'
  have hr0 : (Nat.choose N r : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hr.trans hd)).ne'
  apply (ENNReal.div_eq_div_iff hr0 (by simp) hd0 (by simp)).mpr
  exact_mod_cast (Nat.choose_mul (n := N) hr).symm

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem finset_inter_card_eq_left_iff (s t : Finset α) :
    (s ∩ t).card = s.card ↔ s ⊆ t := by
  constructor
  · intro h
    have he : s ∩ t = s := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by omega)
    rw [← he]
    exact Finset.inter_subset_right
  · intro h
    rw [Finset.inter_eq_left.mpr h]

theorem SubsetExchangeable.containment_card_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (s : Finset α) (d : ℕ) (hd : d ≤ Fintype.card α) :
    p.toOuterMeasure {t | t.card = d ∧ s ⊆ t} =
      p.map Finset.card d *
        ((Nat.choose d s.card : ℝ≥0∞) / (Nat.choose (Fintype.card α) s.card : ℝ≥0∞)) := by
  have he : {t : Finset α | t.card = d ∧ s ⊆ t} =
      {t | t.card = d ∧ (s ∩ t).card = s.card} := by
    ext t
    simp only [Set.mem_setOf_eq, finset_inter_card_eq_left_iff]
  rw [he, hp.intersection_card_probability]
  congr 1
  by_cases hr : s.card ≤ d
  · simp only [hypergeometricMass, if_pos hr, Nat.choose_self, Nat.cast_one, one_mul]
    exact choose_containment_ratio _ _ _ hd hr
  · simp only [hypergeometricMass, if_neg hr, Nat.choose_eq_zero_of_lt (by omega : d < s.card),
      Nat.cast_zero, ENNReal.zero_div]

theorem SubsetExchangeable.containment_conditional_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (s : Finset α) (d : ℕ)
    (hd : d ≤ Fintype.card α) (hp0 : p.map Finset.card d ≠ 0) :
    p.toOuterMeasure {t | t.card = d ∧ s ⊆ t} / p.map Finset.card d =
      (Nat.choose d s.card : ℝ≥0∞) / (Nat.choose (Fintype.card α) s.card : ℝ≥0∞) := by
  rw [hp.containment_card_probability p s d hd, mul_comm,
    ENNReal.mul_div_cancel_right hp0 ((p.map Finset.card).apply_ne_top d)]

end ProbabilityPowering

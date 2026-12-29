import ProbabilityPowering.ExchangeableSubsets

set_option autoImplicit false

/-! # Exact hypergeometric probabilities for independent exchangeable subsets -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The probability of a uniform d-set avoiding a fixed a-set in N labels. -/
def hypergeometricAvoidance (N a d : ℕ) : ℝ≥0∞ :=
  (Nat.choose (N - a) d : ℝ≥0∞) / (Nat.choose N d : ℝ≥0∞)

theorem SubsetExchangeable.subset_card_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (u : Finset α) (d : ℕ) :
    p.toOuterMeasure {t | t ⊆ u ∧ t.card = d} =
      (Nat.choose u.card d : ℝ≥0∞) *
        (p.map Finset.card d / (Nat.choose (Fintype.card α) d : ℝ≥0∞)) := by
  have he : {t : Finset α | t ⊆ u ∧ t.card = d} =
      (↑(u.powersetCard d) : Set (Finset α)) := by
    ext t
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_powersetCard]
  rw [he, PMF.toOuterMeasure_apply_finset]
  trans ∑ _t ∈ u.powersetCard d,
    p.map Finset.card d / (Nat.choose (Fintype.card α) d : ℝ≥0∞)
  · apply Finset.sum_congr rfl
    intro t ht
    rw [hp.mass_eq_cardLaw_div p t, (Finset.mem_powersetCard.mp ht).2]
  · simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

theorem SubsetExchangeable.disjoint_card_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (s : Finset α) (d : ℕ) :
    p.toOuterMeasure {t | t.card = d ∧ Disjoint s t} =
      p.map Finset.card d * hypergeometricAvoidance (Fintype.card α) s.card d := by
  have he : {t : Finset α | t.card = d ∧ Disjoint s t} =
      {t | t ⊆ Finset.univ \ s ∧ t.card = d} := by
    ext t
    simp only [Set.mem_setOf_eq, Finset.subset_sdiff, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  rw [he, hp.subset_card_probability, Finset.card_sdiff_of_subset (Finset.subset_univ s),
    Finset.card_univ]
  simp only [hypergeometricAvoidance, div_eq_mul_inv]
  ac_rfl

/-- The independent product law is constructed from the two supplied PMFs. -/
def independentSubsetPairLaw (p q : PMF (Finset α)) : PMF (Finset α × Finset α) :=
  p.bind (fun s => q.map (fun t => (s, t)))

theorem independentSubsetPairLaw_apply (p q : PMF (Finset α)) (s t : Finset α) :
    independentSubsetPairLaw p q (s, t) = p s * q t := by
  rw [independentSubsetPairLaw, PMF.bind_apply]
  simp only [PMF.map_apply, Prod.mk.injEq]
  trans ∑' a, if s = a then p a * q t else 0
  · apply tsum_congr
    intro a
    by_cases ha : s = a
    · simp [ha]
    · simp [ha]
  · simpa only [eq_comm] using tsum_ite_eq s (fun a => p a * q t)

/-- Exact joint event formula; no positivity of a size-event probability is assumed. -/
theorem independentSubsetPairLaw_disjoint_sizes (p q : PMF (Finset α))
    (hq : SubsetExchangeable q) (a b : ℕ) :
    (independentSubsetPairLaw p q).toOuterMeasure
      {st | st.1.card = a ∧ st.2.card = b ∧ Disjoint st.1 st.2} =
      p.map Finset.card a * q.map Finset.card b *
        hypergeometricAvoidance (Fintype.card α) a b := by
  rw [independentSubsetPairLaw, PMF.toOuterMeasure_bind_apply]
  trans ∑' s : Finset α, (if a = s.card then p s else 0) *
    (q.map Finset.card b * hypergeometricAvoidance (Fintype.card α) a b)
  · apply tsum_congr
    intro s
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hs : a = s.card
    · have he : (fun t : Finset α => (s, t)) ⁻¹'
          {st | st.1.card = a ∧ st.2.card = b ∧ Disjoint st.1 st.2} =
          {t | t.card = b ∧ Disjoint s t} := by
        ext t
        simp [hs]
      rw [he, hq.disjoint_card_probability, if_pos hs, hs]
    · have he : (fun t : Finset α => (s, t)) ⁻¹'
          {st | st.1.card = a ∧ st.2.card = b ∧ Disjoint st.1 st.2} = ∅ := by
        ext t
        simp [Ne.symm hs]
      rw [he, measure_empty, mul_zero, if_neg hs, zero_mul]
  · rw [ENNReal.tsum_mul_right, PMF.map_apply Finset.card p a]
    simp only [mul_assoc]
    congr 1
    apply tsum_congr
    intro s
    split_ifs <;> rfl

end ProbabilityPowering

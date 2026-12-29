import ProbabilityPowering.HypergeometricIntersection

set_option autoImplicit false

/-! # Every intersection size in the finite hypergeometric law

Counting by the chosen elements inside and outside a fixed subset gives
the exact joint size/intersection probability, including zero-mass sizes.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem union_parts_intersections (S u v : Finset α) (hu : u ⊆ S) (hv : v ⊆ Sᶜ) :
    S ∩ (u ∪ v) = u ∧ Sᶜ ∩ (u ∪ v) = v := by
  constructor
  · ext x
    have hux : x ∈ u → x ∈ S := fun h => hu h
    have hvx : x ∈ v → x ∉ S := fun h => Finset.mem_compl.mp (hv h)
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  · ext x
    have hux : x ∈ u → x ∈ S := fun h => hu h
    have hvx : x ∈ v → x ∉ S := fun h => Finset.mem_compl.mp (hv h)
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
    tauto

theorem intersection_size_subsets_card (S : Finset α) (b r : ℕ) (hr : r ≤ b) :
    (((Finset.univ : Finset α).powersetCard b).filter
      (fun t => (S ∩ t).card = r)).card =
      Nat.choose S.card r * Nat.choose (Fintype.card α - S.card) (b - r) := by
  let L := ((Finset.univ : Finset α).powersetCard b).filter
    (fun t => (S ∩ t).card = r)
  let R := (S.powersetCard r).product (Sᶜ.powersetCard (b - r))
  have he : L.card = R.card := by
    apply Finset.card_nbij' (fun t : Finset α => (S ∩ t, Sᶜ ∩ t))
      (fun uv : Finset α × Finset α => uv.1 ∪ uv.2)
    · intro t ht
      obtain ⟨htb, htr⟩ := Finset.mem_filter.mp ht
      have hb := (Finset.mem_powersetCard.mp htb).2
      have he : Sᶜ ∩ t = t \ S := by ext x; simp [and_comm]
      have hc := Finset.card_sdiff_add_card_inter t S
      rw [Finset.inter_comm t S, hb, ← he, htr] at hc
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, htr⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, by
           change (Sᶜ ∩ t).card = b - r
           omega⟩⟩
    · intro uv huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      obtain ⟨huS, huCard⟩ := Finset.mem_powersetCard.mp hu
      obtain ⟨hvS, hvCard⟩ := Finset.mem_powersetCard.mp hv
      have hd : Disjoint uv.1 uv.2 := Finset.disjoint_left.mpr (by
        intro x hx hy
        exact (Finset.mem_compl.mp (hvS hy)) (huS hx))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hd, huCard, hvCard]
        omega
      · rw [(union_parts_intersections S uv.1 uv.2 huS hvS).1, huCard]
    · intro t _
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    · intro uv huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact Prod.ext
        (union_parts_intersections S uv.1 uv.2
          (Finset.mem_powersetCard.mp hu).1 (Finset.mem_powersetCard.mp hv).1).1
        (union_parts_intersections S uv.1 uv.2
          (Finset.mem_powersetCard.mp hu).1 (Finset.mem_powersetCard.mp hv).1).2
  change L.card = _
  rw [he]
  dsimp only [R]
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_compl]

/-- The formula is used only for r<=b, avoiding truncated subtraction in
the out-of-range binomial coefficient b-r. The separate zero theorem covers r>b. -/
def hypergeometricMass (N m b r : ℕ) : ℝ≥0∞ :=
  if r ≤ b then
    (Nat.choose m r : ℝ≥0∞) * (Nat.choose (N - m) (b - r) : ℝ≥0∞) /
      (Nat.choose N b : ℝ≥0∞)
  else 0

theorem hypergeometricMass_eq_zero_of_gt (N m b r : ℕ) (hr : min m b < r) :
    hypergeometricMass N m b r = 0 := by
  by_cases hb : r ≤ b
  · have hm : m < r := by omega
    simp [hypergeometricMass, hb, Nat.choose_eq_zero_of_lt hm]
  · simp [hypergeometricMass, hb]

theorem hypergeometricMass_eq_zero_of_large_size (N m b r : ℕ)
    (hm : m ≤ N) (hb : N < b) : hypergeometricMass N m b r = 0 := by
  by_cases hrb : r ≤ b
  · by_cases hrm : r ≤ m
    · have h : N - m < b - r := by omega
      simp [hypergeometricMass, hrb, Nat.choose_eq_zero_of_lt h]
    · simp [hypergeometricMass, hrb, Nat.choose_eq_zero_of_lt (by omega : m < r)]
  · simp [hypergeometricMass, hrb]

theorem hypergeometricMass_ne_top (N m b r : ℕ) (hm : m ≤ N) :
    hypergeometricMass N m b r ≠ ⊤ := by
  by_cases hb : b ≤ N
  · unfold hypergeometricMass
    split_ifs
    · apply ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
      exact_mod_cast (Nat.choose_pos hb).ne'
    · simp
  · rw [hypergeometricMass_eq_zero_of_large_size N m b r hm (by omega)]
    simp

theorem SubsetExchangeable.intersection_card_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (S : Finset α) (b r : ℕ) :
    p.toOuterMeasure {t | t.card = b ∧ (S ∩ t).card = r} =
      p.map Finset.card b * hypergeometricMass (Fintype.card α) S.card b r := by
  by_cases hr : r ≤ b
  · have he : {t : Finset α | t.card = b ∧ (S ∩ t).card = r} =
        (↑(((Finset.univ : Finset α).powersetCard b).filter
          (fun t => (S ∩ t).card = r)) : Set (Finset α)) := by
      ext t
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [he, PMF.toOuterMeasure_apply_finset]
    trans ∑ _t ∈ ((Finset.univ : Finset α).powersetCard b).filter
      (fun t => (S ∩ t).card = r),
      p.map Finset.card b / (Nat.choose (Fintype.card α) b : ℝ≥0∞)
    · apply Finset.sum_congr rfl
      intro t ht
      rw [hp.mass_eq_cardLaw_div p t,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2]
    · rw [Finset.sum_const, nsmul_eq_mul, intersection_size_subsets_card S b r hr]
      simp only [hypergeometricMass, if_pos hr, Nat.cast_mul, div_eq_mul_inv]
      ac_rfl
  · have he : {t : Finset α | t.card = b ∧ (S ∩ t).card = r} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hc := Finset.card_le_card (show S ∩ t ⊆ t from Finset.inter_subset_right)
      exact hr (by simpa only [ht.1, ht.2] using hc)
    rw [he, measure_empty, hypergeometricMass, if_neg hr, mul_zero]

theorem SubsetExchangeable.intersection_conditional_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (S : Finset α) (b r : ℕ)
    (hb : p.map Finset.card b ≠ 0) :
    p.toOuterMeasure {t | t.card = b ∧ (S ∩ t).card = r} / p.map Finset.card b =
      hypergeometricMass (Fintype.card α) S.card b r := by
  rw [hp.intersection_card_probability p S b r, mul_comm,
    ENNReal.mul_div_cancel_right hb ((p.map Finset.card).apply_ne_top b)]

end ProbabilityPowering

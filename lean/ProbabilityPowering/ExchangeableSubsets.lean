import ProbabilityPowering.UniformBlockSymmetry
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

/-! # Conditional uniformity of exchangeable subsets, including actual collision sets -/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Invariance under every permutation of the finite label universe. -/
def SubsetExchangeable (p : PMF (Finset α)) : Prop :=
  ∀ e : Equiv.Perm α, p.map e.finsetCongr = p

theorem exists_perm_finsetCongr {s t : Finset α} (h : s.card = t.card) :
    ∃ e : Equiv.Perm α, e.finsetCongr s = t := by
  let f := Finset.equivOfCardEq h
  let e : Equiv.Perm α := f.extendSubtype
  have hm (a : α) : a ∈ s ↔ e a ∈ t := by
    constructor
    · exact fun ha => f.extendSubtype_mem a ha
    · intro ha
      by_contra hs
      exact f.extendSubtype_not_mem a hs ha
  refine ⟨e, ?_⟩
  ext x
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hm a).mp ha
  · intro hx
    refine ⟨e.symm x, (hm (e.symm x)).mpr ?_, e.apply_symm_apply x⟩
    simpa using hx

theorem SubsetExchangeable.mass_eq_of_card_eq {p : PMF (Finset α)}
    (hp : SubsetExchangeable p) {s t : Finset α} (h : s.card = t.card) : p s = p t := by
  obtain ⟨e, he⟩ := exists_perm_finsetCongr h
  have hm := congrArg (fun q : PMF (Finset α) => q (e.finsetCongr s)) (hp e)
  dsimp only at hm
  rw [pmf_map_equiv_apply, Equiv.symm_apply_apply, he] at hm
  exact hm

omit [DecidableEq α] in
theorem subsetCardLaw_apply (p : PMF (Finset α)) (d : ℕ) :
    p.map Finset.card d = ∑ s ∈ (Finset.univ : Finset α).powersetCard d, p s := by
  rw [PMF.map_apply, tsum_eq_sum (s := (Finset.univ : Finset α).powersetCard d)]
  · apply Finset.sum_congr rfl
    intro s hs
    simp only [((Finset.mem_powersetCard.mp hs).2).symm, if_true]
  · intro s hs
    have hd : d ≠ s.card := by
      intro h
      exact hs (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, h.symm⟩)
    simp [hd]

theorem SubsetExchangeable.card_mass (p : PMF (Finset α)) (hp : SubsetExchangeable p)
    (s : Finset α) :
    p.map Finset.card s.card = (Nat.choose (Fintype.card α) s.card : ℝ≥0∞) * p s := by
  rw [subsetCardLaw_apply]
  trans ∑ _t ∈ (Finset.univ : Finset α).powersetCard s.card, p s
  · apply Finset.sum_congr rfl
    intro t ht
    exact hp.mass_eq_of_card_eq (Finset.mem_powersetCard.mp ht).2
  · simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

/-- Each set of size d carries the size probability divided by choose(N,d).
This division is justified by the existence of the displayed set. -/
theorem SubsetExchangeable.mass_eq_cardLaw_div (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (s : Finset α) :
    p s = p.map Finset.card s.card / (Nat.choose (Fintype.card α) s.card : ℝ≥0∞) := by
  have hc : (Nat.choose (Fintype.card α) s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Finset.card_le_univ s)).ne'
  rw [hp.card_mass, mul_comm, ENNReal.mul_div_cancel_right hc (ENNReal.natCast_ne_top _)]

section ActualSets

variable [Nonempty α] {k : ℕ}

def uniformBlockSeenLaw (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) : PMF (Finset α) :=
  (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map (fun B => B.word.toFinset)

def uniformBlockExemptLaw (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) : PMF (Finset α) :=
  (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map (fun B => B.toCollisionMap.exempt)

theorem uniformBlockSeenLaw_exchangeable (hk : 0 < k) :
    SubsetExchangeable (uniformBlockSeenLaw α k hk) := by
  intro e
  unfold uniformBlockSeenLaw
  rw [PMF.map_comp]
  have he : (fun B : CollisionBlock α k => e.finsetCongr B.word.toFinset) =
      (fun B => (CollisionBlock.relabelEquiv e B).word.toFinset) := by
    funext B
    simpa only [Equiv.finsetCongr_apply, Finset.map_eq_image] using
      (B.seen_relabel e).symm
  change (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
    (fun B => e.finsetCongr B.word.toFinset) = _
  rw [he]
  exact (PMF.map_comp (CollisionBlock.relabelEquiv e)
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk) (fun B => B.word.toFinset)).symm.trans
      (congrArg (PMF.map (fun B : CollisionBlock α k => B.word.toFinset))
        (uniform_collisionBlockLaw_relabel hk e))

theorem uniformBlockExemptLaw_exchangeable (hk : 0 < k) :
    SubsetExchangeable (uniformBlockExemptLaw α k hk) := by
  intro e
  unfold uniformBlockExemptLaw
  rw [PMF.map_comp]
  have he : (fun B : CollisionBlock α k => e.finsetCongr B.toCollisionMap.exempt) =
      (fun B => (CollisionBlock.relabelEquiv e B).toCollisionMap.exempt) := by
    funext B
    simpa only [Equiv.finsetCongr_apply, Finset.map_eq_image] using
      (B.exempt_relabel e).symm
  change (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
    (fun B => e.finsetCongr B.toCollisionMap.exempt) = _
  rw [he]
  exact (PMF.map_comp (CollisionBlock.relabelEquiv e)
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk) (fun B => B.toCollisionMap.exempt)).symm.trans
      (congrArg (PMF.map (fun B : CollisionBlock α k => B.toCollisionMap.exempt))
        (uniform_collisionBlockLaw_relabel hk e))

theorem uniformBlockSeenLaw_mass (hk : 0 < k) (s : Finset α) :
    uniformBlockSeenLaw α k hk s =
      (uniformBlockSeenLaw α k hk).map Finset.card s.card /
        (Nat.choose (Fintype.card α) s.card : ℝ≥0∞) :=
  (uniformBlockSeenLaw_exchangeable hk).mass_eq_cardLaw_div _ s

theorem uniformBlockExemptLaw_mass (hk : 0 < k) (s : Finset α) :
    uniformBlockExemptLaw α k hk s =
      (uniformBlockExemptLaw α k hk).map Finset.card s.card /
        (Nat.choose (Fintype.card α) s.card : ℝ≥0∞) :=
  (uniformBlockExemptLaw_exchangeable hk).mass_eq_cardLaw_div _ s

end ActualSets

end ProbabilityPowering

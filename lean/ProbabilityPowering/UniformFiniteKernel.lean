import ProbabilityPowering.UniformBlockComplement

set_option autoImplicit false

/-! # The exact finite-uniform image-cardinality kernel

All block laws in this file use the fixed original label type. The current
image enters only through its cardinality, never as a replacement source.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem pmf_outerMeasure_finite_partition {β ι : Type*} [DecidableEq ι]
    (p : PMF β) (f : β → ι) (s : Finset ι) (hf : ∀ x, f x ∈ s) (E : Set β) :
    p.toOuterMeasure E = ∑ i ∈ s, p.toOuterMeasure {x | f x = i ∧ x ∈ E} := by
  letI : MeasurableSpace β := ⊤
  have he : E = ⋃ i ∈ s, {x | f x = i ∧ x ∈ E} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨f x, hf x, rfl, hx⟩
    · rintro ⟨i, _, _, hx⟩
      exact hx
  have hd : Set.PairwiseDisjoint (↑s : Set ι) (fun i => {x : β | f x = i ∧ x ∈ E}) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.1.symm.trans hy.1)
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply p MeasurableSpace.measurableSet_top]
  conv_lhs => rw [he]
  rw [measure_biUnion_finset hd (fun _ _ => MeasurableSpace.measurableSet_top)]
  exact Finset.sum_congr rfl (fun _ _ =>
    PMF.toMeasure_apply_eq_toOuterMeasure_apply p MeasurableSpace.measurableSet_top)

variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

def uniformCardinalityKernel (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) (m ℓ : ℕ) : ℝ≥0∞ :=
  ∑ d ∈ Finset.Icc 1 (Fintype.card α), uniformBlockDistinctLaw α k hk d *
    ∑ r ∈ Finset.range (min m (Fintype.card α - d + 1) + 1),
      if ℓ = m - (r - 1) then
        hypergeometricMass (Fintype.card α) m (Fintype.card α - d + 1) r else 0

theorem uniform_block_image_size_joint (hk : 0 < k) (S : Finset α) (d r ℓ : ℕ)
    (hdN : d ≤ Fintype.card α) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | (B.word.toFinset.card, (S ∩ B.toCollisionMap.exemptᶜ).card) = (d, r) ∧
        (S.image B.toCollisionMap.eval).card = ℓ} =
      if ℓ = S.card - (r - 1) then uniformBlockDistinctLaw α k hk d *
        hypergeometricMass (Fintype.card α) S.card (Fintype.card α - d + 1) r else 0 := by
  by_cases hℓ : ℓ = S.card - (r - 1)
  · rw [if_pos hℓ]
    have he : {B : CollisionBlock α k |
        (B.word.toFinset.card, (S ∩ B.toCollisionMap.exemptᶜ).card) = (d, r) ∧
          (S.image B.toCollisionMap.eval).card = ℓ} =
        {B | B.word.toFinset.card = d ∧ (S ∩ B.toCollisionMap.exemptᶜ).card = r} := by
      ext B
      simp only [Set.mem_setOf_eq, Prod.mk.injEq]
      constructor
      · exact And.left
      · intro h
        refine ⟨h, ?_⟩
        rw [B.toCollisionMap.image_card_exact_complement, h.2]
        exact hℓ.symm
    rw [he, uniformBlock_complement_joint hk S d r hdN]
  · rw [if_neg hℓ]
    have he : {B : CollisionBlock α k |
        (B.word.toFinset.card, (S ∩ B.toCollisionMap.exemptᶜ).card) = (d, r) ∧
          (S.image B.toCollisionMap.eval).card = ℓ} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro B h
      have hr := congrArg Prod.snd h.1
      dsimp only at hr
      have hcard := h.2
      rw [B.toCollisionMap.image_card_exact_complement, hr] at hcard
      exact hℓ hcard.symm
    rw [he, measure_empty]

theorem uniformCardinalityKernel_probability (hk : 0 < k) (S : Finset α) (ℓ : ℕ) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | (S.image B.toCollisionMap.eval).card = ℓ} =
      uniformCardinalityKernel α k hk S.card ℓ := by
  let s := (Finset.Icc 1 (Fintype.card α)).product (Finset.range (S.card + 1))
  have hf : ∀ B : CollisionBlock α k,
      (B.word.toFinset.card, (S ∩ B.toCollisionMap.exemptᶜ).card) ∈ s := by
    intro B
    have hp : 1 ≤ B.word.toFinset.card := by rw [B.seen_card_eq_exempt_add_one]; omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp, Finset.card_le_univ B.word.toFinset⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Finset.card_le_card (show S ∩ B.toCollisionMap.exemptᶜ ⊆ S from
            Finset.inter_subset_left)))⟩
  rw [pmf_outerMeasure_finite_partition _
    (fun B : CollisionBlock α k => (B.word.toFinset.card, (S ∩ B.toCollisionMap.exemptᶜ).card)) s hf]
  dsimp only [s]
  rw [Finset.product_eq_sprod, Finset.sum_product]
  unfold uniformCardinalityKernel
  apply Finset.sum_congr rfl
  intro d hd
  have hdN := (Finset.mem_Icc.mp hd).2
  calc
    _ = ∑ r ∈ Finset.range (S.card + 1),
        if ℓ = S.card - (r - 1) then uniformBlockDistinctLaw α k hk d *
          hypergeometricMass (Fintype.card α) S.card (Fintype.card α - d + 1) r else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      exact uniform_block_image_size_joint hk S d r ℓ hdN
    _ = ∑ r ∈ Finset.range (min S.card (Fintype.card α - d + 1) + 1),
        if ℓ = S.card - (r - 1) then uniformBlockDistinctLaw α k hk d *
          hypergeometricMass (Fintype.card α) S.card (Fintype.card α - d + 1) r else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left _ _) 1))
      intro r _ hr
      have hgt : min S.card (Fintype.card α - d + 1) < r := by
        simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hr
      rw [hypergeometricMass_eq_zero_of_gt _ _ _ _ hgt]
      simp
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp

theorem uniformCardinalityKernel_actual_law (hk : 0 < k) (S : Finset α) :
    ∀ ℓ, (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
      (fun B => (S.image B.toCollisionMap.eval).card) ℓ =
        uniformCardinalityKernel α k hk S.card ℓ := by
  intro ℓ
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact uniformCardinalityKernel_probability hk S ℓ

theorem uniformCardinalityKernel_depends_only_on_card (hk : 0 < k)
    (S U : Finset α) (h : S.card = U.card) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
      (fun B => (S.image B.toCollisionMap.eval).card) =
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
      (fun B => (U.image B.toCollisionMap.eval).card) := by
  apply PMF.ext
  intro ℓ
  rw [uniformCardinalityKernel_actual_law hk S ℓ,
    uniformCardinalityKernel_actual_law hk U ℓ, h]

end ProbabilityPowering

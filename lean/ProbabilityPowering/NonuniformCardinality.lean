import ProbabilityPowering.UniformPairIntegral

set_option autoImplicit false

/-! # Image labels matter for nonuniform sources

A fully supported three-label source gives different next-step merger
probabilities for two images of the same cardinality. The probabilities
come from the actual stopped collision-block law.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem winner_avoid_real_finite {α : Type*} [DecidableEq α] [Fintype α]
    (p : PMF α) {k : ℕ} (hk : 0 < k) (y : α) (A : Finset α) (hy : y ∉ A) :
    (collisionBlockLaw p k hk).toMeasure.real
      {B | B.winner = y ∧ ∀ a ∈ A, wordCounts B.history a = 0} =
      ∑ g ∈ Fintype.piFinset (winnerAvoidBounds k y A),
        ((∑ a, g a).factorial : ℝ) * countWeight p g * mass p y := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure,
    collisionBlockLaw_winner_avoid_probability p hk y A hy,
    ENNReal.toReal_sum (fun g _ => ENNReal.mul_ne_top
      ((iidCountLaw p (∑ a, g a)).apply_ne_top g) (p.apply_ne_top y))]
  apply Finset.sum_congr rfl
  intro g _
  rw [ENNReal.toReal_mul]
  change mass (iidCountLaw p (∑ a, g a)) g * mass p y = _
  rw [iidCountLaw_mass p _ g rfl]

theorem pair_merger_real_finite {α : Type*} [DecidableEq α] [Fintype α]
    (p : PMF α) {k : ℕ} (hk : 0 < k) (a b : α) (hab : a ≠ b) :
    (collisionBlockLaw p k hk).toMeasure.real
      {B | B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      ∑ y : α, ∑ g ∈ Fintype.piFinset (winnerAvoidBounds k y (({a, b} : Finset α).erase y)),
        ((∑ x, g x).factorial : ℝ) * countWeight p g * mass p y := by
  let E := fun y : α => {B : CollisionBlock α k | B.winner = y ∧
    ∀ x ∈ ({a, b} : Finset α).erase y, wordCounts B.history x = 0}
  have he : {B : CollisionBlock α k | B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      ⋃ y, E y := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    constructor
    · intro h
      exact ⟨B.winner, rfl, (B.pair_merge_iff_avoid a b hab).mp h⟩
    · rintro ⟨y, hy, h⟩
      apply (B.pair_merge_iff_avoid a b hab).mpr
      simpa only [hy] using h
  have hd : Pairwise (fun y z => Disjoint (E y) (E z)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro B hy hz
    exact hyz (hy.1.symm.trans hz.1)
  rw [he, measureReal_iUnion_fintype hd (fun _ => (Set.to_countable _).measurableSet)]
  exact Finset.sum_congr rfl (fun y _ => winner_avoid_real_finite p hk y _
    (Finset.notMem_erase y _))

theorem piFinset_three_explicit (b : Fin 3 → Finset ℕ) :
    Fintype.piFinset b =
      (((b 0 ×ˢ b 1) ×ˢ b 2).image (fun t => ![t.1.1, t.1.2, t.2])) := by
  ext g
  simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_product]
  constructor
  · intro hg
    refine ⟨((g 0, g 1), g 2), ⟨⟨hg 0, hg 1⟩, hg 2⟩, ?_⟩
    funext i
    fin_cases i <;> rfl
  · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩ i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

def nonuniformThreeSource : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![1 / 2, 1 / 4, 1 / 4] i : ℝ))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by fin_cases i <;> norm_num)]
      norm_num [Fin.sum_univ_succ])

theorem nonuniformThree_full_support (i : Fin 3) : 0 < mass nonuniformThreeSource i := by
  fin_cases i <;> norm_num [mass, nonuniformThreeSource, PMF.ofFintype_apply]

theorem nonuniformThree_pair_01 :
    (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure.real
      {B | B.toCollisionMap.eval 0 = B.toCollisionMap.eval 1} = 17 / 32 := by
  rw [pair_merger_real_finite _ (by decide) 0 1 (by decide)]
  norm_num [Fin.sum_univ_succ, piFinset_three_explicit, winnerAvoidBounds,
    Finset.range_add_one, countWeight, Fin.prod_univ_succ, mass,
    nonuniformThreeSource, PMF.ofFintype_apply,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem nonuniformThree_pair_12 :
    (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure.real
      {B | B.toCollisionMap.eval 1 = B.toCollisionMap.eval 2} = 1 / 2 := by
  rw [pair_merger_real_finite _ (by decide) 1 2 (by decide)]
  norm_num [Fin.sum_univ_succ, piFinset_three_explicit, winnerAvoidBounds,
    Finset.range_add_one, countWeight, Fin.prod_univ_succ, mass,
    nonuniformThreeSource, PMF.ofFintype_apply,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem pair_image_card_one_iff {α : Type*} [DecidableEq α] (f : α → α) (a b : α) :
    (({a, b} : Finset α).image f).card = 1 ↔ f a = f b := by
  rw [Finset.image_insert, Finset.image_singleton]
  by_cases h : f a = f b
  · simp [h]
  · simp [Finset.card_pair h, h]

theorem nonuniformThree_same_card_different_transition :
    ({0, 1} : Finset (Fin 3)).card = ({1, 2} : Finset (Fin 3)).card ∧
      (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure.real
        {B | (({0, 1} : Finset (Fin 3)).image B.toCollisionMap.eval).card = 1} ≠
      (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure.real
        {B | (({1, 2} : Finset (Fin 3)).image B.toCollisionMap.eval).card = 1} := by
  constructor
  · decide
  · simp only [pair_image_card_one_iff]
    rw [nonuniformThree_pair_01, nonuniformThree_pair_12]
    norm_num

def nonuniformImage01Block : CollisionBlock (Fin 3) 2 :=
  ⟨[0, 1], 0, by decide, by decide⟩

def nonuniformImage12Block : CollisionBlock (Fin 3) 2 :=
  ⟨[1, 2], 1, by decide, by decide⟩

theorem nonuniformThree_image_01_reachable :
    0 < (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure
      {B | B.word.toFinset = ({0, 1} : Finset (Fin 3))} := by
  have hp : 0 < collisionBlockLaw nonuniformThreeSource 2 (by decide) nonuniformImage01Block := by
    norm_num [collisionBlockLaw_apply, blockMass, CollisionBlock.word, wordWeight,
      nonuniformImage01Block, nonuniformThreeSource, PMF.ofFintype_apply]
  have hs : ({nonuniformImage01Block} : Set (CollisionBlock (Fin 3) 2)) ⊆
      {B | B.word.toFinset = ({0, 1} : Finset (Fin 3))} := by
    rintro B rfl
    decide
  have h := measure_mono (μ := (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure) hs
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  exact hp.trans_le h

theorem nonuniformThree_image_12_reachable :
    0 < (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure
      {B | B.word.toFinset = ({1, 2} : Finset (Fin 3))} := by
  have hp : 0 < collisionBlockLaw nonuniformThreeSource 2 (by decide) nonuniformImage12Block := by
    norm_num [collisionBlockLaw_apply, blockMass, CollisionBlock.word, wordWeight,
      nonuniformImage12Block, nonuniformThreeSource, PMF.ofFintype_apply,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hs : ({nonuniformImage12Block} : Set (CollisionBlock (Fin 3) 2)) ⊆
      {B | B.word.toFinset = ({1, 2} : Finset (Fin 3))} := by
    rintro B rfl
    decide
  have h := measure_mono (μ := (collisionBlockLaw nonuniformThreeSource 2 (by decide)).toMeasure) hs
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  exact hp.trans_le h

theorem fresh_image_cardinality_probability (p : PMF (Fin 3)) (S : Finset (Fin 3)) :
    (iidStream p {ω | (S.image (readCollisionBlock 2 (by decide) ω).toCollisionMap.eval).card = 1}) =
      (collisionBlockLaw p 2 (by decide)).toMeasure
        {B | (S.image B.toCollisionMap.eval).card = 1} := by
  change iidStream p ((readCollisionBlock 2 (by decide)) ⁻¹'
    {B | (S.image B.toCollisionMap.eval).card = 1}) = _
  rw [← Measure.map_apply (measurable_readCollisionBlock (by decide))
    (Set.to_countable _).measurableSet, readCollisionBlock_law]

theorem nonuniformThree_actual_transition_witness :
    (iidStream nonuniformThreeSource {ω |
      (({0, 1} : Finset (Fin 3)).image
        (readCollisionBlock 2 (by decide) ω).toCollisionMap.eval).card = 1}).toReal = 17 / 32 ∧
    (iidStream nonuniformThreeSource {ω |
      (({1, 2} : Finset (Fin 3)).image
        (readCollisionBlock 2 (by decide) ω).toCollisionMap.eval).card = 1}).toReal = 1 / 2 := by
  rw [fresh_image_cardinality_probability _ {0, 1}, fresh_image_cardinality_probability _ {1, 2}]
  simp only [pair_image_card_one_iff]
  exact ⟨nonuniformThree_pair_01, nonuniformThree_pair_12⟩

end ProbabilityPowering

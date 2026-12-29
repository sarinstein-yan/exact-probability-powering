import ProbabilityPowering.UniformCollisionCoefficient
import ProbabilityPowering.UniformBlockComplement

set_option autoImplicit false

/-! # The exact winner and count-vector law of a collision block

Each legal history word is included once. Grouping by its count vector
retains the threshold-crossing final draw and its probability.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

def collisionCountCondition (k : ℕ) (y : α) (g : α → ℕ) : Prop :=
  g y + 1 = k ∧ ∀ a, g a < k

def collisionCountHistoryEquiv (y : α) (g : α → ℕ) (hg : collisionCountCondition k y g) :
    {B : CollisionBlock α k // B.winner = y ∧ wordCounts B.history = g} ≃
      {w : List α // wordCounts w = g} where
  toFun B := ⟨B.val.history, B.property.2⟩
  invFun w := ⟨{
    history := w.val
    winner := y
    count_winner := by
      have he := congrFun w.property y
      change w.val.count y = g y at he
      rw [he]
      exact hg.1
    below := fun a => by
      have he := congrFun w.property a
      change w.val.count a = g a at he
      rw [he]
      exact hg.2 a
  }, rfl, w.property⟩
  left_inv B := by
    apply Subtype.ext
    exact CollisionBlock.ext rfl B.property.1.symm
  right_inv w := by
    apply Subtype.ext
    rfl

theorem iidCountLaw_wordWeight_sum (p : PMF α) (g : α → ℕ) :
    (∑' w : {w : List α // wordCounts w = g}, wordWeight p w.val) =
      iidCountLaw p (∑ a, g a) g := by
  rw [iidCountLaw, PMF.map_apply]
  trans ∑' w : List α, if wordCounts w = g then wordWeight p w else 0
  · simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
      tsum_subtype {w : List α | wordCounts w = g} (wordWeight p)
  apply tsum_congr
  intro w
  by_cases hw : wordCounts w = g
  · rw [if_pos hw, if_pos hw.symm, iidList_apply]
    have hl : w.length = ∑ a, g a := by rw [← sum_wordCounts w, hw]
    rw [if_pos hl]
  · rw [if_neg hw, if_neg (Ne.symm hw)]

theorem collisionBlockLaw_count_probability (p : PMF α) (hk : 0 < k) (y : α) (g : α → ℕ)
    (hg : collisionCountCondition k y g) :
    (collisionBlockLaw p k hk).toOuterMeasure
      {B | B.winner = y ∧ wordCounts B.history = g} =
        iidCountLaw p (∑ a, g a) g * p y := by
  let e := collisionCountHistoryEquiv y g hg
  calc
    _ = ∑' B : {B : CollisionBlock α k // B.winner = y ∧ wordCounts B.history = g},
        blockMass p B.val := by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_subtype {B : CollisionBlock α k | B.winner = y ∧ wordCounts B.history = g}
        (blockMass p)).symm
    _ = ∑' B : {B : CollisionBlock α k // B.winner = y ∧ wordCounts B.history = g},
        wordWeight p (e B).val * p y := by
      apply tsum_congr
      intro B
      simp only [blockMass, CollisionBlock.word, wordWeight_append, wordWeight_cons,
        wordWeight_nil, mul_one, B.property.1]
      rfl
    _ = ∑' w : {w : List α // wordCounts w = g}, wordWeight p w.val * p y :=
      e.tsum_eq (fun w => wordWeight p w.val * p y)
    _ = _ := by rw [ENNReal.tsum_mul_right, iidCountLaw_wordWeight_sum]

theorem collisionBlockLaw_count_mass (p : PMF α) (hk : 0 < k) (y : α) (g : α → ℕ) :
    (collisionBlockLaw p k hk).map (fun B => (B.winner, wordCounts B.history)) (y, g) =
      if collisionCountCondition k y g then iidCountLaw p (∑ a, g a) g * p y else 0 := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have he : (fun B : CollisionBlock α k => (B.winner, wordCounts B.history)) ⁻¹' {(y, g)} =
      {B | B.winner = y ∧ wordCounts B.history = g} := by
    ext B
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_setOf_eq]
  rw [he]
  by_cases hg : collisionCountCondition k y g
  · rw [if_pos hg, collisionBlockLaw_count_probability p hk y g hg]
  · rw [if_neg hg]
    have hempty : {B : CollisionBlock α k | B.winner = y ∧ wordCounts B.history = g} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro B ⟨hB, hc⟩
      apply hg
      constructor
      · rw [← hc, ← hB]
        exact B.count_winner
      · intro a
        rw [← hc]
        exact B.below a
    rw [hempty, measure_empty]

def collisionOtherLabels (y : α) (g : α → ℕ) : Finset α :=
  (Finset.univ.filter (fun a => 0 < g a)).erase y

theorem CollisionBlock.exempt_eq_count_support (B : CollisionBlock α k) :
    B.toCollisionMap.exempt = collisionOtherLabels B.winner (wordCounts B.history) := by
  ext a
  simp only [CollisionBlock.mem_exempt, collisionOtherLabels, Finset.mem_erase,
    Finset.mem_filter, Finset.mem_univ, true_and, wordCounts, List.count_pos_iff]

theorem CollisionBlock.distinct_eq_count_support (B : CollisionBlock α k) :
    B.word.toFinset.card = (collisionOtherLabels B.winner (wordCounts B.history)).card + 1 := by
  rw [CollisionBlock.seen_card_eq_exempt_add_one, CollisionBlock.exempt_eq_count_support]

end ProbabilityPowering

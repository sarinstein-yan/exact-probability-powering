import ProbabilityPowering.ProfileWeights

set_option autoImplicit false

/-! # Grouping the actual collision transition by count profiles

Every legal ordering with a prescribed profile is included. The profile
conditions are exactly absence of x, k-1 copies of the winning label y,
and fewer than k copies of every label before the final draw.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ} {x y : α}

def TransitionProfileCondition (k : ℕ) (x y : α) (c : α →₀ ℕ) : Prop :=
  c y + 1 = k ∧ (∀ a, c a < k) ∧ c x = 0

abbrev TransitionProfiles (k : ℕ) (x y : α) :=
  {c : α →₀ ℕ // TransitionProfileCondition k x y c}

abbrev TransitionHistories (k : ℕ) (x y : α) :=
  {w : List α // TransitionProfileCondition k x y (wordProfile w)}

def transitionBlockHistoryEquiv (hxy : x ≠ y) :
    {B : CollisionBlock α k // B.toCollisionMap.eval x = y} ≃ TransitionHistories k x y where
  toFun B := ⟨B.val.history, by
    have he := B.val.transition_iff hxy |>.mp B.property
    refine ⟨?_, ?_, ?_⟩
    · simpa only [wordProfile_apply, ← he.1] using B.val.count_winner
    · intro a
      simpa only [wordProfile_apply] using B.val.below a
    · simpa only [wordProfile_apply] using List.count_eq_zero.mpr he.2⟩
  invFun w := ⟨{
    history := w.val
    winner := y
    count_winner := by simpa only [wordProfile_apply] using w.property.1
    below := by intro a; simpa only [wordProfile_apply] using w.property.2.1 a
  }, by
    apply (CollisionBlock.transition_iff _ hxy).mpr
    refine ⟨rfl, ?_⟩
    exact List.count_eq_zero.mp (by simpa only [wordProfile_apply] using w.property.2.2)⟩
  left_inv B := by
    apply Subtype.ext
    apply CollisionBlock.ext
    · rfl
    · exact (B.val.transition_iff hxy |>.mp B.property).1.symm
  right_inv w := by
    apply Subtype.ext
    rfl

def transitionHistoryProfileEquiv :
    TransitionHistories k x y ≃
      Σ c : TransitionProfiles k x y, {w : List α // wordProfile w = c.val} :=
  Equiv.ofBijective (fun w => ⟨⟨wordProfile w.val, w.property⟩, ⟨w.val, rfl⟩⟩) (by
    constructor
    · intro u v huv
      apply Subtype.ext
      exact congrArg (fun z => z.2.val) huv
    · rintro ⟨⟨c, hc⟩, ⟨w, hw⟩⟩
      change wordProfile w = c at hw
      subst c
      exact ⟨⟨w, hc⟩, rfl⟩)

theorem collisionKernel_transition_subtype (p : PMF α) (k : ℕ) (x y : α) :
    collisionKernel p k x y =
      ∑' B : {B : CollisionBlock α k // B.toCollisionMap.eval x = y}, blockMass p B.val := by
  have ht := tsum_subtype {B : CollisionBlock α k | B.toCollisionMap.eval x = y}
    (blockMass p)
  simpa only [Set.indicator_apply, Set.mem_setOf_eq, collisionKernel, transitionMass] using ht.symm

theorem collisionKernel_history_sum (p : PMF α) (hxy : x ≠ y) :
    collisionKernel p k x y =
      (∑' w : TransitionHistories k x y, wordWeight p w.val) * p y := by
  rw [collisionKernel_transition_subtype, ← ENNReal.tsum_mul_right]
  let e := transitionBlockHistoryEquiv (k := k) hxy
  calc
    _ = ∑' B : {B : CollisionBlock α k // B.toCollisionMap.eval x = y},
        wordWeight p (e B).val * p y := by
      apply tsum_congr
      intro B
      have he := B.val.transition_iff hxy |>.mp B.property
      simp only [blockMass, CollisionBlock.word, wordWeight_append, wordWeight_cons,
        wordWeight_nil, mul_one, he.1]
      rfl
    _ = _ := e.tsum_eq (fun w => wordWeight p w.val * p y)

theorem transitionHistories_profile_sum (p : PMF α) :
    (∑' w : TransitionHistories k x y, wordWeight p w.val) =
      ∑' c : TransitionProfiles k x y,
        ((profileSize c.val).factorial : ℝ≥0∞) * profileWeight p c.val := by
  let e := transitionHistoryProfileEquiv (k := k) (x := x) (y := y)
  calc
    _ = ∑' z : Σ c : TransitionProfiles k x y, {w : List α // wordProfile w = c.val},
        wordWeight p z.2.val := e.tsum_eq (fun z => wordWeight p z.2.val)
    _ = ∑' c : TransitionProfiles k x y,
        ∑' w : {w : List α // wordProfile w = c.val}, wordWeight p w.val :=
      ENNReal.tsum_sigma (fun (c : TransitionProfiles k x y)
        (w : {w : List α // wordProfile w = c.val}) => wordWeight p w.val)
    _ = _ := tsum_congr (fun c => wordProfile_weight_sum p c.val)

theorem collisionKernel_full_profile_sum (p : PMF α) (hxy : x ≠ y) :
    collisionKernel p k x y =
      (∑' c : TransitionProfiles k x y,
        ((profileSize c.val).factorial : ℝ≥0∞) * profileWeight p c.val) * p y := by
  rw [collisionKernel_history_sum p hxy, transitionHistories_profile_sum]

end ProbabilityPowering

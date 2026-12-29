import ProbabilityPowering.CollisionBlock
import ProbabilityPowering.PowerLaw

set_option autoImplicit false

/-!
# Detailed balance from a weighted bijection of stopping words

`blockMass` is the product of source probabilities along the complete legal
stopping word. `collisionKernel` sums precisely those words that send x to y.
The detailed-balance identity is proved before assuming or proving normalization.
The final invariance lemma below explicitly requires block mass one; that
condition must subsequently be discharged by the stopping-time construction.
-/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal

variable {α : Type*} [DecidableEq α] {k : ℕ}

def blockMass (p : PMF α) (B : CollisionBlock α k) : ℝ≥0∞ :=
  wordWeight p B.word

def transitionMass (p : PMF α) (B : CollisionBlock α k) (x y : α) : ℝ≥0∞ :=
  if B.toCollisionMap.eval x = y then blockMass p B else 0

def collisionKernel (p : PMF α) (k : ℕ) (x y : α) : ℝ≥0∞ :=
  ∑' B : CollisionBlock α k, transitionMass p B x y

theorem transitionMass_balance (p : PMF α) (B : CollisionBlock α k)
    {x y : α} (hxy : x ≠ y) :
    p x ^ k * transitionMass p B x y =
      p y ^ k * transitionMass p (B.relabel (Equiv.swap x y)) y x := by
  by_cases h : B.toCollisionMap.eval x = y
  · have hs := B.swap_transition hxy h
    simpa only [transitionMass, if_pos h, if_pos hs, blockMass]
      using collision_transition_weight_balance p B hxy h
  · have hs : (B.relabel (Equiv.swap x y)).toCollisionMap.eval y ≠ x :=
      fun hs => h ((B.swap_transition_iff hxy).mp hs)
    simp only [transitionMass, if_neg h, if_neg hs, mul_zero]

/-- Division-free detailed balance, valid even for zero-mass labels. -/
theorem collisionKernel_balance_raw (p : PMF α) (k : ℕ) (x y : α) :
    p x ^ k * collisionKernel p k x y = p y ^ k * collisionKernel p k y x := by
  by_cases hxy : x = y
  · subst y
    rfl
  · calc
      p x ^ k * collisionKernel p k x y =
          ∑' B : CollisionBlock α k, p x ^ k * transitionMass p B x y :=
        ENNReal.tsum_mul_left.symm
      _ = ∑' B : CollisionBlock α k,
          p y ^ k * transitionMass p (B.relabel (Equiv.swap x y)) y x :=
        tsum_congr (fun B => transitionMass_balance p B hxy)
      _ = ∑' B : CollisionBlock α k, p y ^ k * transitionMass p B y x :=
        (CollisionBlock.swapEquiv (k := k) x y).tsum_eq
          (fun B : CollisionBlock α k => p y ^ k * transitionMass p B y x)
      _ = p y ^ k * collisionKernel p k y x := ENNReal.tsum_mul_left

theorem collisionKernel_detailed_balance (p : PMF α) (k : ℕ) (hk : 0 < k) (x y : α) :
    powered p k hk x * collisionKernel p k x y =
      powered p k hk y * collisionKernel p k y x := by
  have h := congrArg (fun z => z * (powerSum p k)⁻¹) (collisionKernel_balance_raw p k x y)
  simpa only [powered_apply, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

theorem collisionKernel_rowSum (p : PMF α) (k : ℕ) (x : α) :
    ∑' y, collisionKernel p k x y = ∑' B : CollisionBlock α k, blockMass p B := by
  simp only [collisionKernel]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro B
  simpa only [transitionMass, eq_comm] using
    (tsum_ite_eq (B.toCollisionMap.eval x) (fun _ => blockMass p B))

theorem collisionKernel_invariant_of_blockMass_one (p : PMF α) (k : ℕ) (hk : 0 < k)
    (hblocks : ∑' B : CollisionBlock α k, blockMass p B = 1) (y : α) :
    ∑' x, powered p k hk x * collisionKernel p k x y = powered p k hk y := by
  calc
    (∑' x, powered p k hk x * collisionKernel p k x y) =
        ∑' x, powered p k hk y * collisionKernel p k y x :=
      tsum_congr (fun x => collisionKernel_detailed_balance p k hk x y)
    _ = powered p k hk y * ∑' x, collisionKernel p k y x := ENNReal.tsum_mul_left
    _ = powered p k hk y := by rw [collisionKernel_rowSum, hblocks, mul_one]

end ProbabilityPowering

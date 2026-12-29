import ProbabilityPowering.CollisionStopping
import ProbabilityPowering.IIDList

set_option autoImplicit false

/-!
# Finite-time stationary coupling

A fresh collision map applied to an independent powered sample preserves the
powered law. The same is true of every fixed number of backward-composed maps.
This is a finite-time result; exactness of the stopped output still requires
coalescence and the limiting coupling argument.
-/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α] {k : ℕ}

def collisionStep (p : PMF α) (k : ℕ) (hk : 0 < k) (x : α) : PMF α :=
  (collisionBlockLaw p k hk).map (fun B => B.toCollisionMap.eval x)

theorem collisionStep_apply (p : PMF α) (hk : 0 < k) (x y : α) :
    collisionStep p k hk x y = collisionKernel p k x y := by
  simp only [collisionStep, PMF.map_apply, collisionBlockLaw_apply, collisionKernel]
  apply tsum_congr
  intro B
  simp only [transitionMass, eq_comm]

theorem collisionStep_stationary (p : PMF α) (hk : 0 < k) :
    (powered p k hk).bind (collisionStep p k hk) = powered p k hk := by
  apply PMF.ext
  intro y
  simp only [PMF.bind_apply, collisionStep_apply]
  exact collisionKernel_invariant p hk y

theorem independent_collision_map_stationary (p : PMF α) (hk : 0 < k) :
    (collisionBlockLaw p k hk).bind
      (fun B => (powered p k hk).map B.toCollisionMap.eval) = powered p k hk := by
  change (collisionBlockLaw p k hk).bind
    (fun B => (powered p k hk).bind (fun x => PMF.pure (B.toCollisionMap.eval x))) = _
  rw [PMF.bind_comm]
  exact collisionStep_stationary p hk

def backwardSampleLaw (p : PMF α) (k : ℕ) (hk : 0 < k) (n : ℕ) (q : PMF α) : PMF α :=
  (iidList (collisionBlockLaw p k hk) n).bind
    (fun Bs => q.map (CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap)))

theorem backwardSampleLaw_zero (p : PMF α) (hk : 0 < k) (q : PMF α) :
    backwardSampleLaw p k hk 0 q = q := by
  simp only [backwardSampleLaw, iidList, PMF.pure_bind, List.map_nil,
    CollisionMap.backward, PMF.map_id]

theorem backwardSampleLaw_succ (p : PMF α) (hk : 0 < k) (n : ℕ) (q : PMF α) :
    backwardSampleLaw p k hk (n + 1) q =
      (collisionBlockLaw p k hk).bind
        (fun B => (backwardSampleLaw p k hk n q).map B.toCollisionMap.eval) := by
  simp only [backwardSampleLaw, iidList, PMF.bind_bind, PMF.bind_map,
    PMF.map_bind, PMF.map_comp, Function.comp_def, List.map_cons, CollisionMap.backward]

theorem backwardSampleLaw_stationary (p : PMF α) (hk : 0 < k) (n : ℕ) :
    backwardSampleLaw p k hk n (powered p k hk) = powered p k hk := by
  induction n with
  | zero => exact backwardSampleLaw_zero p hk _
  | succ n ih =>
    rw [backwardSampleLaw_succ, ih]
    exact independent_collision_map_stationary p hk

end ProbabilityPowering

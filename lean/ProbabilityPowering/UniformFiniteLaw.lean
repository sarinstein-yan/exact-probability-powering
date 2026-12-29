import ProbabilityPowering.UniformFiniteKernelProperties
import ProbabilityPowering.UniformFiniteMarkov

set_option autoImplicit false

/-! # Arbitrary independent current images

An arbitrary law for the current image is sampled independently of one
fresh collision block. The same original-source kernel gives its joint
before/after cardinality law.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

def uniformImageStepLaw (hk : 0 < k) (q : PMF (Finset α)) : PMF (ℕ × ℕ) :=
  q.bind (fun S => (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
    (fun B => (S.card, (S.image B.toCollisionMap.eval).card)))

theorem uniformImageStepLaw_apply (hk : 0 < k) (q : PMF (Finset α)) (m ℓ : ℕ) :
    uniformImageStepLaw hk q (m, ℓ) =
      q.map Finset.card m * uniformCardinalityKernel α k hk m ℓ := by
  rw [uniformImageStepLaw, PMF.bind_apply]
  trans ∑' S : Finset α, (if m = S.card then q S else 0) *
    uniformCardinalityKernel α k hk m ℓ
  · apply tsum_congr
    intro S
    by_cases hm : m = S.card
    · rw [if_pos hm]
      have hpair : (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
          (fun B => (S.card, (S.image B.toCollisionMap.eval).card)) (m, ℓ) =
          (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
            (fun B => (S.image B.toCollisionMap.eval).card) ℓ := by
        rw [PMF.map_apply, PMF.map_apply]
        apply tsum_congr
        intro B
        simp only [Prod.mk.injEq, hm, true_and]
        split_ifs <;> rfl
      rw [hpair, uniformCardinalityKernel_actual_law hk S ℓ, hm]
    · rw [if_neg hm, zero_mul, PMF.map_apply]
      simp only [Prod.mk.injEq, hm, false_and, if_false, tsum_zero, mul_zero]
  · rw [ENNReal.tsum_mul_right, PMF.map_apply Finset.card q m]
    congr 1
    apply tsum_congr
    intro S
    split_ifs <;> rfl

theorem uniformImageStepLaw_conditional (hk : 0 < k) (q : PMF (Finset α)) (m ℓ : ℕ)
    (hm : q.map Finset.card m ≠ 0) :
    uniformImageStepLaw hk q (m, ℓ) / q.map Finset.card m =
      uniformCardinalityKernel α k hk m ℓ := by
  rw [uniformImageStepLaw_apply, mul_comm,
    ENNReal.mul_div_cancel_right hm ((q.map Finset.card).apply_ne_top m)]

end ProbabilityPowering

import ProbabilityPowering.TransitionProfiles
import ProbabilityPowering.RandomMapLaw

set_option autoImplicit false

/-! # The manuscript's explicit count-profile coefficient

The residual counts vanish at x and y and lie in {0,...,k-1} elsewhere.
Every product is over their finite support. No source support is truncated.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ} {x y : α}

def ResidualProfileCondition (k : ℕ) (x y : α) (c : α →₀ ℕ) : Prop :=
  c x = 0 ∧ c y = 0 ∧ ∀ a, c a < k

abbrev ResidualProfiles (k : ℕ) (x y : α) :=
  {c : α →₀ ℕ // ResidualProfileCondition k x y c}

def residualFullProfileEquiv (hk : 0 < k) (hxy : x ≠ y) :
    ResidualProfiles k x y ≃ TransitionProfiles k x y where
  toFun c := ⟨c.val + Finsupp.single y (k - 1), by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, c.property.2.1, zero_add]
      omega
    · intro a
      by_cases ha : a = y
      · subst a
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, c.property.2.1, zero_add]
        omega
      · simpa [Finsupp.single_apply, ha] using c.property.2.2 a
    · simp [hxy, c.property.1]⟩
  invFun c := ⟨c.val.erase y, by
    refine ⟨?_, ?_, ?_⟩
    · simpa [Finsupp.erase_apply, hxy] using c.property.2.2
    · simp
    · intro a
      by_cases ha : a = y
      · subst a
        simpa using hk
      · simpa [Finsupp.erase_apply, ha] using c.property.2.1 a⟩
  left_inv c := by
    apply Subtype.ext
    ext a
    by_cases ha : a = y
    · subst a
      simp [c.property.2.1]
    · simp [ha]
  right_inv c := by
    apply Subtype.ext
    ext a
    have hy : c.val y = k - 1 := by have h := c.property.1; omega
    by_cases ha : a = y
    · subst a
      simp [hy]
    · simp [ha]

def residualProfileWeight (p : PMF α) (k : ℕ) (c : α →₀ ℕ) : ℝ≥0∞ :=
  (((k - 1 + profileSize c).factorial : ℝ≥0∞) /
    (((k - 1).factorial : ℝ≥0∞) * (profileFactorial c : ℝ≥0∞))) * profileMonomial p c

def countProfileCoefficient (p : PMF α) (k : ℕ) (x y : α) : ℝ≥0∞ :=
  ∑' c : ResidualProfiles k x y, residualProfileWeight p k c.val

omit [DecidableEq α] in
theorem full_profile_weight_factor (p : PMF α) (hk : 0 < k)
    (c : α →₀ ℕ) (hy : c y = 0) :
    ((profileSize (c + Finsupp.single y (k - 1))).factorial : ℝ≥0∞) *
        profileWeight p (c + Finsupp.single y (k - 1)) * p y =
      p y ^ k * residualProfileWeight p k c := by
  rw [profileSize_add, profileSize_single, Nat.add_comm (profileSize c),
    profileWeight_eq, profileMonomial_add, profileMonomial_single,
    profileFactorial_add_single c y (k - 1) hy]
  simp only [Nat.cast_mul, residualProfileWeight, div_eq_mul_inv]
  have hp : p y ^ (k - 1) * p y = p y ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [mul_comm (profileFactorial c : ℝ≥0∞) ((k - 1).factorial : ℝ≥0∞)]
  calc
    _ = (p y ^ (k - 1) * p y) *
        (((k - 1 + profileSize c).factorial : ℝ≥0∞) *
          (((k - 1).factorial : ℝ≥0∞) * (profileFactorial c : ℝ≥0∞))⁻¹ *
          profileMonomial p c) := by ac_rfl
    _ = _ := by rw [hp]

theorem collisionKernel_countProfile_factorization (p : PMF α) (hk : 0 < k) (hxy : x ≠ y) :
    collisionKernel p k x y = p y ^ k * countProfileCoefficient p k x y := by
  rw [collisionKernel_full_profile_sum p hxy, ← ENNReal.tsum_mul_right]
  let e := residualFullProfileEquiv (x := x) (y := y) hk hxy
  calc
    _ = ∑' c : ResidualProfiles k x y,
        ((profileSize (e c).val).factorial : ℝ≥0∞) * profileWeight p (e c).val * p y :=
      (e.tsum_eq (fun c => ((profileSize c.val).factorial : ℝ≥0∞) *
        profileWeight p c.val * p y)).symm
    _ = ∑' c : ResidualProfiles k x y, p y ^ k * residualProfileWeight p k c.val := by
      apply tsum_congr
      intro c
      exact full_profile_weight_factor p hk c.val c.property.2.1
    _ = _ := ENNReal.tsum_mul_left

def residualProfileSwapEquiv : ResidualProfiles k x y ≃ ResidualProfiles k y x where
  toFun c := ⟨c.val, c.property.2.1, c.property.1, c.property.2.2⟩
  invFun c := ⟨c.val, c.property.2.1, c.property.1, c.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq α] in
theorem countProfileCoefficient_symmetric (p : PMF α) (k : ℕ) (x y : α) :
    countProfileCoefficient p k x y = countProfileCoefficient p k y x :=
  (residualProfileSwapEquiv (k := k) (x := x) (y := y)).tsum_eq
    (fun c => residualProfileWeight p k c.val)

section Probability
variable [Countable α]

theorem countProfileCoefficient_ne_top (p : PMF α) (hk : 0 < k) (hxy : x ≠ y)
    (hy : p y ≠ 0) : countProfileCoefficient p k x y ≠ ⊤ := by
  have hn : collisionKernel p k x y ≠ ⊤ := by
    rw [← collisionStep_apply p hk x y]
    exact (collisionStep p k hk x).apply_ne_top y
  rw [collisionKernel_countProfile_factorization p hk hxy] at hn
  intro h
  apply hn
  rw [h, ENNReal.mul_top (pow_ne_zero k hy)]

theorem collisionStep_profile_factorization (p : PMF α) (hk : 0 < k) (hxy : x ≠ y) :
    collisionStep p k hk x y = p y ^ k * countProfileCoefficient p k x y := by
  rw [collisionStep_apply, collisionKernel_countProfile_factorization p hk hxy]

omit [Countable α] in
theorem collisionKernel_profile_detailed_balance (p : PMF α) (hk : 0 < k) (hxy : x ≠ y) :
    powered p k hk x * collisionKernel p k x y =
      powered p k hk y * collisionKernel p k y x := by
  rw [collisionKernel_countProfile_factorization p hk hxy,
    collisionKernel_countProfile_factorization p hk (Ne.symm hxy),
    countProfileCoefficient_symmetric p k y x]
  simp only [powered_apply, div_eq_mul_inv]
  ac_rfl

end Probability
end ProbabilityPowering

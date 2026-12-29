import ProbabilityPowering.MainTextCorollaries

set_option autoImplicit false

/-! # Composition of exact probability powers

This is the identity q_l(q_k(p)) = q_(k*l)(p) from the discussion.
It is valid for arbitrary PMFs, including countably infinite support.
-/

noncomputable section
namespace ProbabilityPowering

theorem realPowerSum_powered {α : Type*} (p : PMF α) (k l : ℕ) (hk : 0 < k) :
    realPowerSum (powered p k hk) l = realPowerSum p (k * l) / realPowerSum p k ^ l := by
  simp only [realPowerSum_eq_tsum, powered_mass, div_pow, ← pow_mul]
  exact tsum_div_const

theorem powered_composition {α : Type*} (p : PMF α) (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    powered (powered p k hk) l hl = powered p (k * l) (Nat.mul_pos hk hl) := by
  apply PMF.ext
  intro i
  apply (ENNReal.toReal_eq_toReal_iff'
    ((powered (powered p k hk) l hl).apply_ne_top i)
    ((powered p (k * l) (Nat.mul_pos hk hl)).apply_ne_top i)).mp
  change mass (powered (powered p k hk) l hl) i = mass (powered p (k * l) _) i
  rw [powered_mass, powered_mass, powered_mass, realPowerSum_powered, div_pow, ← pow_mul]
  have hS := (realPowerSum_pos p hk).ne'
  have hT := (realPowerSum_pos p (Nat.mul_pos hk hl)).ne'
  field_simp

end ProbabilityPowering

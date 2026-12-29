import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false

/-!
# Powered probability laws

The source law and its powered target, as specified in ProbabilityPowering `theory.tex`.
The definitions work for every probability mass function, without a finite
support or rational-probability restriction. These are specifications; the
sample-only algorithm does not receive this PMF as computational input.
-/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal

variable {α : Type*}

def powerSum (p : PMF α) (k : ℕ) : ℝ≥0∞ := ∑' i, p i ^ k

theorem apply_pow_le (p : PMF α) {k : ℕ} (hk : 0 < k) (i : α) :
    p i ^ k ≤ p i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  calc
    p i ^ (n + 1) = p i ^ n * p i := pow_succ _ _
    _ ≤ 1 * p i := mul_le_mul_left (pow_le_one₀ (zero_le _) (p.coe_le_one i)) _
    _ = p i := one_mul _

theorem powerSum_le_one (p : PMF α) {k : ℕ} (hk : 0 < k) :
    powerSum p k ≤ 1 := by
  calc
    powerSum p k ≤ ∑' i, p i := ENNReal.tsum_le_tsum (apply_pow_le p hk)
    _ = 1 := p.tsum_coe

theorem powerSum_pos (p : PMF α) (k : ℕ) : 0 < powerSum p k := by
  obtain ⟨i, hi⟩ := p.support_nonempty
  exact lt_of_lt_of_le (ENNReal.pow_pos ((p.apply_pos_iff i).mpr hi) k) (ENNReal.le_tsum i)

theorem powerSum_ne_zero (p : PMF α) (k : ℕ) : powerSum p k ≠ 0 :=
  ne_of_gt (powerSum_pos p k)

theorem powerSum_ne_top (p : PMF α) {k : ℕ} (hk : 0 < k) : powerSum p k ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (powerSum_le_one p hk) ENNReal.one_lt_top)

def powered (p : PMF α) (k : ℕ) (hk : 0 < k) : PMF α :=
  PMF.normalize (fun i => p i ^ k) (powerSum_ne_zero p k) (powerSum_ne_top p hk)

theorem powered_apply (p : PMF α) (k : ℕ) (hk : 0 < k) (i : α) :
    powered p k hk i = p i ^ k / powerSum p k := rfl

theorem powered_mul_powerSum (p : PMF α) (k : ℕ) (hk : 0 < k) (i : α) :
    powered p k hk i * powerSum p k = p i ^ k := by
  rw [powered_apply, div_eq_mul_inv]
  exact ENNReal.inv_mul_cancel_right (powerSum_ne_zero p k) (powerSum_ne_top p hk)

theorem support_powered (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (powered p k hk).support = p.support := by
  ext i
  rw [powered, PMF.mem_support_normalize_iff, PMF.mem_support_iff]
  exact pow_ne_zero_iff (Nat.ne_of_gt hk)

@[simp] theorem powered_one (p : PMF α) : powered p 1 (by decide) = p := by
  apply PMF.ext
  intro i
  simp [powered_apply, powerSum]

/-- Real-valued mass, used to match the usual real notation in the manuscript. -/
def mass (p : PMF α) (i : α) : ℝ := (p i).toReal

def realPowerSum (p : PMF α) (k : ℕ) : ℝ := (powerSum p k).toReal

theorem realPowerSum_eq_tsum (p : PMF α) (k : ℕ) :
    realPowerSum p k = ∑' i, mass p i ^ k := by
  rw [realPowerSum, powerSum, ENNReal.tsum_toReal_eq (fun i => ENNReal.pow_ne_top (p.apply_ne_top i))]
  simp only [mass, ENNReal.toReal_pow]

theorem realPowerSum_pos (p : PMF α) {k : ℕ} (hk : 0 < k) :
    0 < realPowerSum p k :=
  ENNReal.toReal_pos (powerSum_ne_zero p k) (powerSum_ne_top p hk)

theorem powered_mass (p : PMF α) (k : ℕ) (hk : 0 < k) (i : α) :
    mass (powered p k hk) i = mass p i ^ k / realPowerSum p k := by
  simp only [mass, powered_apply, ENNReal.toReal_div, ENNReal.toReal_pow, realPowerSum]

theorem mass_nonneg (p : PMF α) (i : α) : 0 ≤ mass p i := ENNReal.toReal_nonneg

theorem mass_le_one (p : PMF α) (i : α) : mass p i ≤ 1 := by
  simpa [mass] using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i)

theorem tsum_mass (p : PMF α) : ∑' i, mass p i = 1 := by
  simp only [mass]
  rw [← ENNReal.tsum_toReal_eq (p.apply_ne_top), p.tsum_coe, ENNReal.toReal_one]

end ProbabilityPowering

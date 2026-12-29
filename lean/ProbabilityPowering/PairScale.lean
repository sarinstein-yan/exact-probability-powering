import ProbabilityPowering.PairProbability

set_option autoImplicit false

/-! # Collision scales for the labels outside a selected pair -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

def outsidePowerSum (p : PMF α) (k : ℕ) (x z : α) : ℝ :=
  ∑' a : outsidePair x z, mass p a ^ k

def outsideCollisionScale (p : PMF α) (k : ℕ) (x z : α) : ℝ :=
  outsidePowerSum p k x z ^ (1 / (k : ℝ))

omit [DecidableEq α] in
theorem outsidePowerSum_nonneg (p : PMF α) (k : ℕ) (x z : α) :
    0 ≤ outsidePowerSum p k x z := tsum_nonneg (fun a => pow_nonneg (mass_nonneg p a) k)

omit [DecidableEq α] in
theorem outsideCollisionScale_nonneg (p : PMF α) (k : ℕ) (x z : α) :
    0 ≤ outsideCollisionScale p k x z :=
  Real.rpow_nonneg (outsidePowerSum_nonneg p k x z) _

omit [DecidableEq α] in
theorem outsideCollisionScale_pow (p : PMF α) {k : ℕ} (hk : 0 < k) (x z : α) :
    outsideCollisionScale p k x z ^ k = outsidePowerSum p k x z := by
  simpa only [outsideCollisionScale, one_div] using
    Real.rpow_inv_natCast_pow (outsidePowerSum_nonneg p k x z) hk.ne'

omit [DecidableEq α] in
theorem hasSum_outsideRates_power (p : PMF α) {k : ℕ} (hk : 0 < k) (x z : α) :
    HasSum (fun a : outsidePair x z => (sourceRates p a : ℝ) ^ k)
      (outsideCollisionScale p k x z ^ k) := by
  rw [outsideCollisionScale_pow p hk]
  exact ((hasSum_mass_power p hk).summable.subtype (outsidePair x z)).hasSum

theorem outsidePowerSum_decomposition (p : PMF α) {k : ℕ} (hk : 0 < k)
    (x z : α) (hxz : x ≠ z) :
    mass p x ^ k + mass p z ^ k + outsidePowerSum p k x z = realPowerSum p k := by
  let S : Finset α := {x, z}
  have hs := hasSum_mass_power p hk
  have h := hs.summable.sum_add_tsum_subtype_compl S
  have he : {a : α | a ∉ S} = outsidePair x z := by
    ext a
    simp [S, outsidePair]
  change (∑ a ∈ S, mass p a ^ k) +
    (∑' a : {a : α | a ∉ S}, mass p a ^ k) = _ at h
  rw [he, hs.tsum_eq] at h
  simpa [S, hxz, Ne.symm hxz, outsidePowerSum] using h

theorem outsideCollisionScale_le (p : PMF α) {k : ℕ} (hk : 0 < k)
    (x z : α) (hxz : x ≠ z) : outsideCollisionScale p k x z ≤ collisionScale p k := by
  apply (pow_le_pow_iff_left₀ (outsideCollisionScale_nonneg p k x z)
    (collisionScale_pos p hk).le hk.ne').mp
  rw [outsideCollisionScale_pow p hk, collisionScale_pow p hk]
  have h := outsidePowerSum_decomposition p hk x z hxz
  have hx := pow_nonneg (mass_nonneg p x) k
  have hz := pow_nonneg (mass_nonneg p z) k
  linarith

def pairScaleFactor (k : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ k) ^ (1 / (k : ℝ))

theorem pairScaleFactor_pos {k : ℕ} (hk : 0 < k) : 0 < pairScaleFactor k := by
  apply Real.rpow_pos_of_pos
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hk.ne')

theorem pairScaleFactor_pow {k : ℕ} (hk : 0 < k) :
    pairScaleFactor k ^ k = 1 - (1 / 2 : ℝ) ^ k := by
  have hb : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hk.ne')).le
  simpa only [pairScaleFactor, one_div] using Real.rpow_inv_natCast_pow hb hk.ne'

theorem outsideCollisionScale_small_pair (p : PMF α) {k : ℕ} (hk : 0 < k)
    (x z : α) (hxz : x ≠ z) (hsmall : mass p x + mass p z ≤ collisionScale p k / 2) :
    collisionScale p k * pairScaleFactor k ≤ outsideCollisionScale p k x z := by
  apply (pow_le_pow_iff_left₀
    (mul_nonneg (collisionScale_pos p hk).le (pairScaleFactor_pos hk).le)
    (outsideCollisionScale_nonneg p k x z) hk.ne').mp
  rw [mul_pow, pairScaleFactor_pow hk, outsideCollisionScale_pow p hk, collisionScale_pow p hk]
  have hp := pow_add_pow_le (mass_nonneg p x) (mass_nonneg p z) hk.ne'
  have hs := pow_le_pow_left₀ (add_nonneg (mass_nonneg p x) (mass_nonneg p z)) hsmall k
  have he : (collisionScale p k / 2) ^ k = realPowerSum p k * (1 / 2 : ℝ) ^ k := by
    rw [div_eq_mul_inv, mul_pow, collisionScale_pow p hk]
    simp only [one_div]
  rw [he] at hs
  have hd := outsidePowerSum_decomposition p hk x z hxz
  nlinarith

theorem outsideCollisionScale_pos_of_small_pair (p : PMF α) {k : ℕ} (hk : 0 < k)
    (x z : α) (hxz : x ≠ z) (hsmall : mass p x + mass p z ≤ collisionScale p k / 2) :
    0 < outsideCollisionScale p k x z :=
  lt_of_lt_of_le (mul_pos (collisionScale_pos p hk) (pairScaleFactor_pos hk))
    (outsideCollisionScale_small_pair p hk x z hxz hsmall)

theorem poissonCounts_noCollision_lower {ι : Type*} [Countable ι] (rate : ι → ℝ≥0)
    (t : ℝ≥0) {k : ℕ} (hk : 0 < k) {a : ℝ}
    (hs : HasSum (fun i => (rate i : ℝ) ^ k) (a ^ k)) :
    ENNReal.ofReal (Real.exp (-((a * t) ^ k / (k.factorial : ℝ)))) ≤
      poissonCountsLaw rate t (poissonNoCollision k) := by
  rw [poissonCounts_noCollision_exp rate t hk hs]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
    (tsum_collisionLog_le hk (fun i => (rate i).coe_nonneg) t.coe_nonneg hs)))

variable [Countable α]

theorem outside_noCollision_lower (p : PMF α) {k : ℕ} (hk : 0 < k)
    (x z : α) (hxz : x ≠ z) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-((collisionScale p k * t) ^ k / (k.factorial : ℝ)))) ≤
      poissonCountsLaw (fun a : outsidePair x z => sourceRates p a) t (poissonNoCollision k) := by
  apply le_trans _ (poissonCounts_noCollision_lower _ t hk (hasSum_outsideRates_power p hk x z))
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀
    (mul_nonneg (outsideCollisionScale_nonneg p k x z) t.coe_nonneg)
    (mul_le_mul_of_nonneg_right (outsideCollisionScale_le p hk x z hxz) t.coe_nonneg) k

theorem outside_noCollision_small_pair_upper (p : PMF α) {k : ℕ} (hk : 0 < k)
    (x z : α) (hxz : x ≠ z) (hsmall : mass p x + mass p z ≤ collisionScale p k / 2)
    (t : ℝ≥0) :
    poissonCountsLaw (fun a : outsidePair x z => sourceRates p a) t (poissonNoCollision k) ≤
      ENNReal.ofReal (collisionPhi k (outsideCollisionScale p k x z * t)) :=
  (poissonCounts_noCollision_bounds _ t hk (outsideCollisionScale_pos_of_small_pair p hk x z hxz hsmall)
    (hasSum_outsideRates_power p hk x z)).2

end ProbabilityPowering

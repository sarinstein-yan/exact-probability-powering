import ProbabilityPowering.BinaryWalkHitting

set_option autoImplicit false

/-! # Identification of the actual absorption probability

The closed forms are compared to the proved actual first-step law through
the finite Dirichlet uniqueness theorem, rather than being substituted for
the sampler's probability by definition.
-/

noncomputable section
namespace ProbabilityPowering
open scoped Classical ENNReal

theorem binaryWalkHitUpper_fair (p : PMF (Fin 2)) (hp : (p 0).toReal = 1 / 2)
    (L : ℕ) (hL : 0 < L) (i : Fin (L + 1)) :
    (binaryWalkHitUpper p L i).toReal = i.val / (L : ℝ) := by
  have hp0 : p 0 ≠ 0 := by intro h; simp [h] at hp
  have hp1 : (p 1).toReal = 1 / 2 := by have hs := binary_pmf_real_sum p; linarith
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have h := binaryWalkHitUpper_dirichlet p hp0 L (fun j => j.val / (L : ℝ))
    (by
      intro j hj
      by_cases he : j = Fin.last L
      · subst j; simp [hL0]
      · rw [if_neg he]
        have hz : j.val = 0 := hj.resolve_right (fun h => he (Fin.ext h))
        simp [hz])
    (by
      intro j hj
      have hj1 : 1 ≤ j.val := by simp only [binaryWalkBoundary, not_or] at hj; omega
      simp only [binaryWalkStep_up L j hj, binaryWalkStep_down L j hj,
        hp, hp1, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj1]
      ring)
  exact congrFun h i

theorem binaryWalkHitUpper_fair_from_zero (p : PMF (Fin 2))
    (hp : (p 0).toReal = 1 / 2) (k : ℕ) (hk : 0 < k) :
    (binaryWalkHitUpper p (2 * k) ⟨k, by omega⟩).toReal = 1 / 2 := by
  rw [binaryWalkHitUpper_fair p hp (2 * k) (by omega)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem binaryWalkHitUpper_biased (p : PMF (Fin 2)) (hp : p 0 ≠ 0)
    (hne : (p 0).toReal ≠ 1 / 2) (L : ℕ) (hL : 0 < L) (i : Fin (L + 1)) :
    (binaryWalkHitUpper p L i).toReal =
      (1 - ((p 1).toReal / (p 0).toReal) ^ i.val) /
        (1 - ((p 1).toReal / (p 0).toReal) ^ L) := by
  let u := (p 0).toReal
  let d := (p 1).toReal
  let r := d / u
  have hu : 0 < u := ENNReal.toReal_pos hp (p.apply_ne_top 0)
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hs : u + d = 1 := binary_pmf_real_sum p
  have hur : u * r = d := by dsimp [r]; field_simp
  have hr : 0 ≤ r := div_nonneg hd hu.le
  have hr1 : r ≠ 1 := by intro he; rw [he] at hur; dsimp [u, d] at *; apply hne; linarith
  have hrL : r ^ L ≠ 1 := by
    intro he
    apply hr1
    apply (pow_left_inj₀ hr zero_le_one (by omega : L ≠ 0)).mp
    simpa using he
  have hden : 1 - r ^ L ≠ 0 := sub_ne_zero.mpr (Ne.symm hrL)
  have h := binaryWalkHitUpper_dirichlet p hp L (fun j => (1 - r ^ j.val) / (1 - r ^ L))
    (by
      intro j hj
      by_cases he : j = Fin.last L
      · subst j; simp [hden]
      · rw [if_neg he]
        have hz : j.val = 0 := hj.resolve_right (fun h => he (Fin.ext h))
        simp [hz])
    (by
      intro j hj
      have hj1 : 1 ≤ j.val := by simp only [binaryWalkBoundary, not_or] at hj; omega
      simp only [binaryWalkStep_up L j hj, binaryWalkStep_down L j hj]
      change (1 - r ^ j.val) / (1 - r ^ L) =
        u * ((1 - r ^ (j.val + 1)) / (1 - r ^ L)) +
          d * ((1 - r ^ (j.val - 1)) / (1 - r ^ L))
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1
      have hpw : r ^ j.val = r ^ (j.val - 1) * r := by
        rw [← pow_succ]; congr 1; omega
      rw [pow_succ, hpw]
      have h1 := congrArg (fun z : ℝ => z * (r ^ (j.val - 1) * r)) hur
      have h2 := congrArg (fun z : ℝ => z * (r ^ (j.val - 1) * r)) hs
      have h3 := congrArg (fun z : ℝ => z * r ^ (j.val - 1)) hur
      nlinarith)
  exact congrFun h i

theorem binaryWalkHitUpper_biased_from_zero (p : PMF (Fin 2)) (hp : p 0 ≠ 0)
    (hne : (p 0).toReal ≠ 1 / 2) (k : ℕ) (hk : 0 < k) :
    (binaryWalkHitUpper p (2 * k) ⟨k, by omega⟩).toReal =
      (p 0).toReal ^ k / ((p 0).toReal ^ k + (p 1).toReal ^ k) := by
  rw [binaryWalkHitUpper_biased p hp hne (2 * k) (by omega)]
  let u := (p 0).toReal
  let d := (p 1).toReal
  have hu : 0 < u := ENNReal.toReal_pos hp (p.apply_ne_top 0)
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hs : u + d = 1 := binary_pmf_real_sum p
  have hud : u ≠ d := by intro he; apply hne; dsimp [u, d] at *; linarith
  have huk : u ^ k ≠ 0 := ne_of_gt (pow_pos hu k)
  have hpow : u ^ k ≠ d ^ k := fun he => hud
    ((pow_left_inj₀ hu.le hd (by omega : k ≠ 0)).mp he)
  have hsum : u ^ k + d ^ k ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos hu k) (pow_nonneg hd k))
  change (1 - (d / u) ^ k) / (1 - (d / u) ^ (2 * k)) = u ^ k / (u ^ k + d ^ k)
  rw [show 2 * k = k * 2 by omega, pow_mul, div_pow]
  have hden : 1 - (d ^ k / u ^ k) ^ 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hq : 0 ≤ d ^ k / u ^ k := div_nonneg (pow_nonneg hd k) (pow_nonneg hu.le k)
    have hq1 : d ^ k / u ^ k = 1 := by nlinarith
    apply hpow
    have he' := (div_eq_one_iff_eq huk).mp hq1
    exact he'.symm
  apply (div_eq_div_iff hden hsum).mpr
  field_simp [huk]
  ring

end ProbabilityPowering

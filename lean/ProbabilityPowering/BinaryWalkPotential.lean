import ProbabilityPowering.BinaryWalkLaw

set_option autoImplicit false

/-! # Finite supersolutions for every binary input law

The escape potential proves termination. We derive the exact expected cost
for a fair coin separately.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Classical ENNReal

theorem binary_pmf_sum (p : PMF (Fin 2)) : p 0 + p 1 = 1 := by
  simpa only [tsum_fintype, Fin.sum_univ_two] using p.tsum_coe

theorem binary_pmf_real_sum (p : PMF (Fin 2)) : (p 0).toReal + (p 1).toReal = 1 := by
  have h := congrArg ENNReal.toReal (binary_pmf_sum p)
  simpa only [ENNReal.toReal_add (p.apply_ne_top 0) (p.apply_ne_top 1),
    ENNReal.toReal_one] using h

theorem binaryWalkMean_le_real_superSolution (p : PMF (Fin 2)) (L : ℕ)
    (V : Fin (L + 1) → ℝ) (hV0 : ∀ i, 0 ≤ V i)
    (hV : ∀ i, (if binaryWalkBoundary L i then 0 else 1) +
      (p 0).toReal * V (binaryWalkStep L i 0) +
      (p 1).toReal * V (binaryWalkStep L i 1) ≤ V i) (i : Fin (L + 1)) :
    binaryWalkMean p L i ≤ ENNReal.ofReal (V i) := by
  apply binaryWalkMean_le_superSolution p L (fun j => ENNReal.ofReal (V j))
  intro j
  rw [Fin.sum_univ_two]
  have hz : (if binaryWalkBoundary L j then (0 : ℝ) else 1) ≥ 0 := by split_ifs <;> norm_num
  have hu := mul_nonneg (ENNReal.toReal_nonneg (a := p 0)) (hV0 (binaryWalkStep L j 0))
  have hd := mul_nonneg (ENNReal.toReal_nonneg (a := p 1)) (hV0 (binaryWalkStep L j 1))
  have h := ENNReal.ofReal_le_ofReal (hV j)
  rw [ENNReal.ofReal_add (add_nonneg hz hu) hd, ENNReal.ofReal_add hz hu,
    ENNReal.ofReal_mul (ENNReal.toReal_nonneg (a := p 0)),
    ENNReal.ofReal_mul (ENNReal.toReal_nonneg (a := p 1)),
    ENNReal.ofReal_toReal (p.apply_ne_top 0),
    ENNReal.ofReal_toReal (p.apply_ne_top 1)] at h
  have he : ENNReal.ofReal (if binaryWalkBoundary L j then (0 : ℝ) else 1) =
      if binaryWalkBoundary L j then 0 else 1 := by split_ifs <;> simp
  rw [he, add_assoc] at h
  exact h

def binaryWalkEscapePotential (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  (2 / (p 0).toReal) ^ L - (2 / (p 0).toReal) ^ i.val

theorem binaryWalkEscapePotential_nonneg (p : PMF (Fin 2)) (hp : p 0 ≠ 0)
    (L : ℕ) (i : Fin (L + 1)) : 0 ≤ binaryWalkEscapePotential p L i := by
  have hq : 0 < (p 0).toReal := ENNReal.toReal_pos hp (p.apply_ne_top 0)
  have hq1 : (p 0).toReal ≤ 1 := by
    simpa using (ENNReal.toReal_le_toReal (p.apply_ne_top 0) ENNReal.one_ne_top).mpr
      (p.coe_le_one 0)
  have ha : 1 ≤ 2 / (p 0).toReal := (le_div_iff₀ hq).mpr (by linarith)
  exact sub_nonneg.mpr (pow_le_pow_right₀ ha (by omega : i.val ≤ L))

theorem binaryWalkEscapePotential_superSolution (p : PMF (Fin 2)) (hp : p 0 ≠ 0)
    (L : ℕ) (i : Fin (L + 1)) :
    (if binaryWalkBoundary L i then 0 else 1) +
      (p 0).toReal * binaryWalkEscapePotential p L (binaryWalkStep L i 0) +
      (p 1).toReal * binaryWalkEscapePotential p L (binaryWalkStep L i 1) ≤
        binaryWalkEscapePotential p L i := by
  have hsum := binary_pmf_real_sum p
  by_cases hi : binaryWalkBoundary L i
  · rw [if_pos hi, binaryWalkStep_boundary L i hi 0, binaryWalkStep_boundary L i hi 1]
    have hs := congrArg (fun z : ℝ => z * binaryWalkEscapePotential p L i) hsum
    nlinarith
  · rw [if_neg hi]
    let q := (p 0).toReal
    let r := (p 1).toReal
    let a := 2 / q
    have hq : 0 < q := ENNReal.toReal_pos hp (p.apply_ne_top 0)
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hqa : q * a = 2 := by dsimp [a]; field_simp
    have ha : 2 ≤ a := (le_div_iff₀ hq).mpr (by dsimp [q, r] at *; linarith)
    have hn : 0 < i.val := by simp only [binaryWalkBoundary, not_or] at hi; omega
    have hpow : a ^ i.val = a ^ (i.val - 1) * a := by
      rw [← pow_succ]; congr 1; omega
    have hpow2 : a ^ (i.val + 1) = a ^ (i.val - 1) * a * a := by rw [pow_succ, hpow]
    have hb : 1 ≤ a ^ (i.val - 1) := one_le_pow₀ (by linarith)
    have hbr : 0 ≤ a ^ (i.val - 1) * r := mul_nonneg (by linarith) hr
    have hba : 2 ≤ a ^ (i.val - 1) * a := by nlinarith
    simp only [binaryWalkEscapePotential, binaryWalkStep_up L i hi,
      binaryWalkStep_down L i hi]
    change 1 + q * (a ^ L - a ^ (i.val + 1)) + r * (a ^ L - a ^ (i.val - 1)) ≤
      a ^ L - a ^ i.val
    have he : (a ^ L - a ^ i.val) -
        (q * (a ^ L - a ^ (i.val + 1)) + r * (a ^ L - a ^ (i.val - 1))) =
        a ^ (i.val - 1) * a + a ^ (i.val - 1) * r := by
      rw [hpow, hpow2]
      have hs : q + r = 1 := hsum
      have hs' := congrArg (fun z : ℝ => z * a ^ L) hs
      have hqa' := congrArg (fun z : ℝ => z * (a ^ (i.val - 1) * a)) hqa
      nlinarith
    linarith

theorem binaryWalkMean_finite (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkMean p L i ≠ ⊤ := by
  by_cases hp : p 0 = 0
  · have hp1 : p 1 = 1 := by simpa [hp] using binary_pmf_sum p
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply binaryWalkMean_le_real_superSolution p L (fun j => (j.val : ℝ))
      (fun j => by positivity) _ i
    intro j
    simp only [hp, hp1, ENNReal.toReal_zero, ENNReal.toReal_one, zero_mul, one_mul, add_zero]
    by_cases hj : binaryWalkBoundary L j
    · rw [if_pos hj, binaryWalkStep_boundary L j hj]; simp
    · rw [if_neg hj, binaryWalkStep_down L j hj]
      have hn : 1 ≤ j.val := by simp only [binaryWalkBoundary, not_or] at hj; omega
      rw [Nat.cast_sub hn]; norm_num
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (binaryWalkMean_le_real_superSolution p L (binaryWalkEscapePotential p L)
        (binaryWalkEscapePotential_nonneg p hp L)
        (binaryWalkEscapePotential_superSolution p hp L) i)

end ProbabilityPowering

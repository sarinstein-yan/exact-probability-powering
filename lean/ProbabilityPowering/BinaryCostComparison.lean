import ProbabilityPowering.BinaryCollisionBounds

set_option autoImplicit false

/-! # Strict binary comparison with early-abort group rejection

The comparison uses the charged costs of both algorithms on the original
oracle. Nondegeneracy means both supported labels have positive mass.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α]

theorem binary_realPowerSum_lt_one (p : PMF α) (k : ℕ) (hk : 2 ≤ k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b)
    (ha : 0 < mass p a) (hb : 0 < mass p b) : realPowerSum p k < 1 := by
  rw [realPowerSum_binary p (by omega) a b hab hp]
  have hs := binary_mass_complement p a b hab hp
  have h₁ := pow_le_pow_of_le_one (mass_nonneg p a) (mass_le_one p a) hk
  have h₂ := pow_le_pow_of_le_one (mass_nonneg p b) (mass_le_one p b) hk
  have hprod := mul_pos ha hb
  nlinarith

def meanGroupTrialLength (p : PMF α) (k : ℕ) : ℝ :=
  2 + ∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2)

omit [DecidableEq α] [Countable α] in
theorem meanGroupTrialLength_pos (p : PMF α) (k : ℕ) :
    0 < meanGroupTrialLength p k := by
  have h : 0 ≤ ∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2) :=
    Finset.sum_nonneg (fun j _ => (realPowerSum_pos p (by omega)).le)
  unfold meanGroupTrialLength
  linarith

theorem binary_meanGroupTrialLength_lt (p : PMF α) (k : ℕ) (hk : 2 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b)
    (ha : 0 < mass p a) (hb : 0 < mass p b) : meanGroupTrialLength p k < k := by
  have hs : (∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2)) <
      ∑ _j ∈ Finset.range (k - 2), (1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
      (show (Finset.range (k - 2)).Nonempty by simp; omega)
    intro j _
    exact binary_realPowerSum_lt_one p (j + 2) (by omega) a b hab hp ha hb
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at hs
  unfold meanGroupTrialLength
  linarith

section Probability
variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem square_collisionTime_tail_two (p : PMF α) :
    (iidStream p {ω | (2 : WithTop ℕ) < collisionTime 2 ω}).toReal =
      1 - realPowerSum p 2 := by
  have he : {ω : ℕ → α | (2 : WithTop ℕ) < collisionTime 2 ω} =
      {ω | groupConstantPrefix 2 ω}ᶜ := by
    ext ω
    have hc : groupConstantPrefix 2 ω ↔ ω 0 = ω 1 := by
      constructor
      · intro h
        exact (h 1 (by decide)).symm
      · intro h i hi
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl
        · rfl
        · exact h.symm
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, hc,
      ← square_collisionTime_le_two_iff, not_le]
    norm_cast
  change (iidStream p).real _ = _
  rw [he, measureReal_compl (measurableSet_groupConstantPrefix 2), probReal_univ]
  congr 1
  change (iidStream p {ω | groupConstantPrefix 2 ω}).toReal = _
  rw [iidStream_groupConstantPrefix p (by decide)]
  rfl

theorem binary_meanCollisionTime_square (p : PMF α)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    meanCollisionTime p 2 = 3 - realPowerSum p 2 := by
  rw [binary_meanCollisionTime_eq_sum p 2 (by decide) a b hab hp]
  have h₀ := collisionTime_tail_one_of_lt p 2 0 (by decide)
  have h₁ := collisionTime_tail_one_of_lt p 2 1 (by decide)
  norm_num at h₀ h₁
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h₀, h₁, square_collisionTime_tail_two]
  norm_num only [ENNReal.toReal_one]
  ring

theorem binary_meanGroupTrialLength_lt_collision (p : PMF α) (k : ℕ) (hk : 2 ≤ k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b)
    (ha : 0 < mass p a) (hb : 0 < mass p b) :
    meanGroupTrialLength p k < meanCollisionTime p k := by
  rcases eq_or_lt_of_le hk with rfl | hk'
  · rw [binary_meanCollisionTime_square p a b hab hp]
    have hs := binary_realPowerSum_lt_one p 2 (by decide) a b hab hp ha hb
    simp only [meanGroupTrialLength, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, add_zero]
    linarith
  · exact (binary_meanGroupTrialLength_lt p k hk' a b hab hp ha hb).trans_le
      (meanCollisionTime_ge_threshold p k (by omega))

theorem binary_groupCost_lt_cftpCost (p : PMF α) (k : ℕ) (hk : 2 ≤ k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b)
    (ha : 0 < mass p a) (hb : 0 < mass p b) :
    meanGroupOracleCost p k (by omega) < meanOracleCost p k := by
  rw [meanGroupOracleCost_formula p hk, binary_meanOracleCost p (by omega) a b hab hp]
  exact (div_lt_div_iff_of_pos_right (realPowerSum_pos p (by omega))).mpr
    (binary_meanGroupTrialLength_lt_collision p k hk a b hab hp ha hb)

theorem binary_cftp_group_cost_ratio (p : PMF α) (k : ℕ) (hk : 2 ≤ k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    meanOracleCost p k / meanGroupOracleCost p k (by omega) =
      meanCollisionTime p k / meanGroupTrialLength p k := by
  rw [meanGroupOracleCost_formula p hk, binary_meanOracleCost p (by omega) a b hab hp]
  change (_ / realPowerSum p k) / (meanGroupTrialLength p k / realPowerSum p k) = _
  field_simp [ne_of_gt (realPowerSum_pos p (by omega : 0 < k)),
    ne_of_gt (meanGroupTrialLength_pos p k)]

theorem binary_cftp_group_cost_ratio_gt_one (p : PMF α) (k : ℕ) (hk : 2 ≤ k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b)
    (ha : 0 < mass p a) (hb : 0 < mass p b) :
    1 < meanOracleCost p k / meanGroupOracleCost p k (by omega) := by
  rw [binary_cftp_group_cost_ratio p k hk a b hab hp]
  exact (one_lt_div (meanGroupTrialLength_pos p k)).mpr
    (binary_meanGroupTrialLength_lt_collision p k hk a b hab hp ha hb)

end Probability

theorem fairBinary_cost_bounds (k : ℕ) (hk : 0 < k) :
    (1 / 2 : ℝ) * k * 2 ^ k ≤ meanOracleCost (uniformSource 1) k ∧
      meanOracleCost (uniformSource 1) k ≤ (k : ℝ) * 2 ^ k := by
  have hp : ∀ x ∈ (uniformSource 1).support, x = (0 : Fin 2) ∨ x = (1 : Fin 2) := by
    intro x _
    fin_cases x <;> simp
  obtain ⟨hl, hu⟩ := binary_meanCollisionTime_bounds (uniformSource 1) k hk
    (0 : Fin 2) 1 (by decide) hp
  have hpw : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast] at hu
  rw [fairBinary_meanOracleCost k hk, hpw]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (2 : ℝ) ^ (k - 1))]
  · nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2 : ℝ) ^ (k - 1)),
      pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)]

end ProbabilityPowering

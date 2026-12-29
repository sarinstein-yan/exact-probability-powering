import ProbabilityPowering.UniformFiniteKernel

set_option autoImplicit false

/-! # Stochasticity and exact coefficients of the finite cardinality kernel -/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

theorem uniformCardinalityKernel_binomial_formula (hk : 0 < k) (m ℓ : ℕ) :
    uniformCardinalityKernel α k hk m ℓ =
      ∑ d ∈ Finset.Icc 1 (Fintype.card α), uniformBlockDistinctLaw α k hk d *
        ∑ r ∈ Finset.range (min m (Fintype.card α - d + 1) + 1),
          ((Nat.choose m r : ℝ≥0∞) *
            (Nat.choose (Fintype.card α - m) (Fintype.card α - d + 1 - r) : ℝ≥0∞) /
            (Nat.choose (Fintype.card α) (Fintype.card α - d + 1) : ℝ≥0∞)) *
              (if ℓ = m - (r - 1) then 1 else 0) := by
  unfold uniformCardinalityKernel
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hrb : r ≤ Fintype.card α - d + 1 := by
    have h := Finset.mem_range.mp hr
    omega
  rw [hypergeometricMass, if_pos hrb]
  split_ifs <;> simp

theorem uniformCardinalityKernel_eq_zero_of_gt (hk : 0 < k) (m ℓ : ℕ) (hℓ : m < ℓ) :
    uniformCardinalityKernel α k hk m ℓ = 0 := by
  unfold uniformCardinalityKernel
  apply Finset.sum_eq_zero
  intro d _
  have hinner : (∑ r ∈ Finset.range (min m (Fintype.card α - d + 1) + 1),
      if ℓ = m - (r - 1) then
        hypergeometricMass (Fintype.card α) m (Fintype.card α - d + 1) r else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    exact if_neg (by omega)
  rw [hinner, mul_zero]

theorem uniformCardinalityKernel_tsum (hk : 0 < k) (m : ℕ) (hm : m ≤ Fintype.card α) :
    ∑' ℓ, uniformCardinalityKernel α k hk m ℓ = 1 := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α)) (by simpa only [Finset.card_univ] using hm)
  have h := ((collisionBlockLaw (PMF.uniformOfFintype α) k hk).map
    (fun B => (S.image B.toCollisionMap.eval).card)).tsum_coe
  simpa only [uniformCardinalityKernel_actual_law hk S, hS] using h

theorem uniformCardinalityKernel_row_sum (hk : 0 < k) (m : ℕ)
    (hm : m ≤ Fintype.card α) :
    ∑ ℓ ∈ Finset.range (m + 1), uniformCardinalityKernel α k hk m ℓ = 1 := by
  rw [← uniformCardinalityKernel_tsum hk m hm]
  symm
  apply tsum_eq_sum
  intro ℓ hℓ
  exact uniformCardinalityKernel_eq_zero_of_gt hk m ℓ (by
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hℓ)

theorem uniformCardinalityKernel_le_one (hk : 0 < k) (m ℓ : ℕ)
    (hm : m ≤ Fintype.card α) : uniformCardinalityKernel α k hk m ℓ ≤ 1 := by
  rw [← uniformCardinalityKernel_tsum hk m hm]
  exact ENNReal.le_tsum ℓ

theorem uniformCardinalityKernel_ne_top (hk : 0 < k) (m ℓ : ℕ)
    (hm : m ≤ Fintype.card α) : uniformCardinalityKernel α k hk m ℓ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (uniformCardinalityKernel_le_one hk m ℓ hm)

theorem uniformCardinalityKernel_singleton (hk : 0 < k) :
    uniformCardinalityKernel α k hk 1 1 = 1 := by
  let a : α := Classical.choice inferInstance
  have h := uniformCardinalityKernel_actual_law hk ({a} : Finset α) 1
  calc
    _ = ∑' B : CollisionBlock α k, blockMass (PMF.uniformOfFintype α) B := by
      simpa using h.symm
    _ = 1 := (collisionBlockLaw (PMF.uniformOfFintype α) k hk).tsum_coe

end ProbabilityPowering

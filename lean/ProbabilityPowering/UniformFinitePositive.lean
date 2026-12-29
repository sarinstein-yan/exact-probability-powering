import ProbabilityPowering.UniformFiniteKernelProperties
import ProbabilityPowering.BinaryBoundary

set_option autoImplicit false

/-! # Positive absorption probability in the finite uniform kernel

Every nonempty image can collapse in one step through an actual constant
collision block. This proves positivity of the recursion denominator.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

theorem uniformBlockDistinctLaw_one (hk : 0 < k) :
    uniformBlockDistinctLaw α k hk 1 = powerSum (PMF.uniformOfFintype α) k := by
  rw [uniformBlockDistinctLaw, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  have he : (fun B : CollisionBlock α k => B.word.toFinset.card) ⁻¹' {1} =
      constantCollisionEvent := by
    ext B
    simp only [Set.mem_preimage, Set.mem_singleton_iff, constantCollisionEvent,
      Set.mem_setOf_eq, B.seen_card_eq_exempt_add_one]
    simp
  rw [he, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    ((Set.to_countable _).measurableSet), collisionBlockLaw_constant_probability]

theorem uniformBlockDistinctLaw_one_pos (hk : 0 < k) :
    0 < uniformBlockDistinctLaw α k hk 1 := by
  rw [uniformBlockDistinctLaw_one]
  exact powerSum_pos _ k

theorem uniformBlockDistinctLaw_one_formula (hk : 0 < k) :
    uniformBlockDistinctLaw α k hk 1 = ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [uniformBlockDistinctLaw_one, powerSum, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.succ_sub_one, pow_succ]
  have hn : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α)).ne'
  calc
    _ = ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) *
        ((Fintype.card α : ℝ≥0∞)⁻¹) ^ j := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _), one_mul]

theorem uniformCardinalityKernel_to_one_lower (hk : 0 < k) (m : ℕ)
    (hm : 0 < m) (hmN : m ≤ Fintype.card α) :
    uniformBlockDistinctLaw α k hk 1 ≤ uniformCardinalityKernel α k hk m 1 := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α)) (by simpa only [Finset.card_univ] using hmN)
  have hne : S.Nonempty := Finset.card_pos.mp (by simpa only [hS] using hm)
  rw [← hS, ← uniformCardinalityKernel_probability hk S 1, uniformBlockDistinctLaw_one,
    ← collisionBlockLaw_constant_probability (PMF.uniformOfFintype α) hk,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ((Set.to_countable _).measurableSet)]
  apply (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure.mono
  intro B hB
  have hE : B.toCollisionMap.exempt = ∅ := hB
  change (S.image B.toCollisionMap.eval).card = 1
  have heval : B.toCollisionMap.eval = fun _ => B.winner := by
    funext x
    simp [CollisionMap.eval, hE]
    rfl
  rw [heval]
  have himage : S.image (fun _ => B.winner) = {B.winner} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨y, _, hy⟩
      exact hy.symm
    · intro hx
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, hx.symm⟩
  rw [himage, Finset.card_singleton]

theorem uniformCardinalityKernel_to_one_pos (hk : 0 < k) (m : ℕ)
    (hm : 0 < m) (hmN : m ≤ Fintype.card α) :
    0 < uniformCardinalityKernel α k hk m 1 :=
  (uniformBlockDistinctLaw_one_pos hk).trans_le
    (uniformCardinalityKernel_to_one_lower hk m hm hmN)

theorem uniformCardinalityKernel_diagonal_lt_one (hk : 0 < k) (m : ℕ)
    (hm : 2 ≤ m) (hmN : m ≤ Fintype.card α) :
    uniformCardinalityKernel α k hk m m < 1 := by
  have hsum : uniformCardinalityKernel α k hk m m +
      uniformCardinalityKernel α k hk m 1 ≤ 1 := by
    calc
      _ = ∑ ℓ ∈ ({m, 1} : Finset ℕ), uniformCardinalityKernel α k hk m ℓ := by
        simp [show m ≠ 1 by omega]
      _ ≤ ∑' ℓ, uniformCardinalityKernel α k hk m ℓ := ENNReal.sum_le_tsum _
      _ = 1 := uniformCardinalityKernel_tsum hk m hmN
  have hfin := uniformCardinalityKernel_ne_top hk m m hmN
  have hfin₁ := uniformCardinalityKernel_ne_top hk m 1 hmN
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsum
  rw [ENNReal.toReal_add hfin hfin₁, ENNReal.toReal_one] at hreal
  have hpos : 0 < (uniformCardinalityKernel α k hk m 1).toReal :=
    ENNReal.toReal_pos (ne_of_gt (uniformCardinalityKernel_to_one_pos hk m (by omega) hmN)) hfin₁
  apply (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_one]
  linarith

theorem uniformCardinalityKernel_denominator_pos (hk : 0 < k) (m : ℕ)
    (hm : 2 ≤ m) (hmN : m ≤ Fintype.card α) :
    0 < 1 - (uniformCardinalityKernel α k hk m m).toReal := by
  have h := (ENNReal.toReal_lt_toReal (uniformCardinalityKernel_ne_top hk m m hmN)
    ENNReal.one_ne_top).mpr (uniformCardinalityKernel_diagonal_lt_one hk m hm hmN)
  rw [ENNReal.toReal_one] at h
  linarith

end ProbabilityPowering

import ProbabilityPowering.BinaryCollisionBounds

set_option autoImplicit false

/-! # Exact finite computation of fair binary collision tails

The recursive weight is identified with the law of the original IID prefix.
Its evaluation uses kernel-checked arithmetic, not sampled estimates.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal NNReal Classical

section General
variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
local instance binaryFiniteListMeasurable : MeasurableSpace (List α) := ⊤

theorem collisionTime_tail_eq_iidList (p : PMF α) (k n : ℕ) :
    iidStream p {ω | (n : WithTop ℕ) < collisionTime k ω} =
      (iidList p n).toOuterMeasure {w | ∀ a, w.count a < k} := by
  have he : {ω : ℕ → α | (n : WithTop ℕ) < collisionTime k ω} =
      (fun ω => samples ω n) ⁻¹' {w | ∀ a, w.count a < k} := by
    ext ω
    exact collisionTime_gt_iff k n ω
  rw [he, ← Measure.map_apply (measurable_samples_top n)
    MeasurableSpace.measurableSet_top, iidStream_samples_law,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]

end General

def fairBinaryCompletionWeight (k : ℕ) : ℕ → ℕ → ℕ → ℝ≥0
  | 0, u, v => if u < k ∧ v < k then 1 else 0
  | n + 1, u, v => 2⁻¹ *
      (fairBinaryCompletionWeight k n (u + 1) v +
        fairBinaryCompletionWeight k n u (v + 1))

theorem fairBinaryCompletionWeight_law (k n u v : ℕ) :
    (iidList (uniformSource 1) n).toOuterMeasure
      {w | w.count (0 : Fin 2) + u < k ∧ w.count (1 : Fin 2) + v < k} =
      (fairBinaryCompletionWeight k n u v : ℝ≥0∞) := by
  induction n generalizing u v with
  | zero =>
    by_cases h : u < k ∧ v < k <;>
      simp [iidList, PMF.toOuterMeasure_pure_apply, fairBinaryCompletionWeight, h]
  | succ n ih =>
    rw [iidList, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fin.sum_univ_two]
    have h₀ : (List.cons (0 : Fin 2)) ⁻¹'
        {w | w.count (0 : Fin 2) + u < k ∧ w.count (1 : Fin 2) + v < k} =
        {w | w.count (0 : Fin 2) + (u + 1) < k ∧ w.count (1 : Fin 2) + v < k} := by
      ext w
      simp [Nat.add_assoc, Nat.add_comm]
    have h₁ : (List.cons (1 : Fin 2)) ⁻¹'
        {w | w.count (0 : Fin 2) + u < k ∧ w.count (1 : Fin 2) + v < k} =
        {w | w.count (0 : Fin 2) + u < k ∧ w.count (1 : Fin 2) + (v + 1) < k} := by
      ext w
      simp [Nat.add_assoc, Nat.add_comm]
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, h₀, h₁, ih, ih]
    simp [uniformSource, PMF.uniformOfFintype_apply, fairBinaryCompletionWeight,
      ENNReal.coe_add, ENNReal.coe_mul, mul_add]

theorem fairBinary_collisionTime_tail (k n : ℕ) :
    (iidStream (uniformSource 1) {ω | (n : WithTop ℕ) < collisionTime k ω}).toReal =
      (fairBinaryCompletionWeight k n 0 0 : ℝ) := by
  rw [collisionTime_tail_eq_iidList]
  have he : {w : List (Fin 2) | ∀ a, w.count a < k} =
      {w | w.count (0 : Fin 2) + 0 < k ∧ w.count (1 : Fin 2) + 0 < k} := by
    ext w
    simp [Fin.forall_fin_succ]
  rw [he, fairBinaryCompletionWeight_law]
  rfl

theorem fairBinary_meanCollisionTime_finite (k : ℕ) (hk : 0 < k) :
    meanCollisionTime (uniformSource 1) k =
      ∑ j ∈ Finset.range (2 * k - 1), (fairBinaryCompletionWeight k j 0 0 : ℝ) := by
  have hp : ∀ x ∈ (uniformSource 1).support, x = (0 : Fin 2) ∨ x = (1 : Fin 2) := by
    intro x _
    fin_cases x <;> simp
  rw [binary_meanCollisionTime_eq_sum (uniformSource 1) k hk (0 : Fin 2) 1 (by decide) hp]
  exact Finset.sum_congr rfl (fun j _ => fairBinary_collisionTime_tail k j)

end ProbabilityPowering

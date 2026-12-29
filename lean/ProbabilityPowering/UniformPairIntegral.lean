import ProbabilityPowering.WinnerAvoidance
import ProbabilityPowering.UniformPairGeometric

set_option autoImplicit false

/-! # Exact merger integral for the actual uniform collision map -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

omit [Fintype α] in
theorem CollisionBlock.pair_merge_iff_avoid (B : CollisionBlock α k)
    (a b : α) (hab : a ≠ b) :
    B.toCollisionMap.eval a = B.toCollisionMap.eval b ↔
      ∀ x ∈ ({a, b} : Finset α).erase B.winner, wordCounts B.history x = 0 := by
  have he : B.toCollisionMap.eval a = B.toCollisionMap.eval b ↔
      a ∉ B.toCollisionMap.exempt ∧ b ∉ B.toCollisionMap.exempt := by
    simpa only [not_not, not_or] using not_congr (B.toCollisionMap.eval_ne_eval_iff hab)
  rw [he]
  constructor
  · rintro ⟨ha, hb⟩ x hx
    obtain ⟨hxw, hx⟩ := Finset.mem_erase.mp hx
    have hxnot : x ∉ B.toCollisionMap.exempt := by
      rcases Finset.mem_insert.mp hx with hxa | hxb
      · simpa only [hxa] using ha
      · simpa only [Finset.mem_singleton.mp hxb] using hb
    change B.history.count x = 0
    apply List.count_eq_zero.mpr
    intro hmem
    exact hxnot ((B.mem_exempt x).mpr ⟨hxw, hmem⟩)
  · intro h
    have hnot (x : α) (hx : x ∈ ({a, b} : Finset α)) : x ∉ B.toCollisionMap.exempt := by
      intro hm
      obtain ⟨hxw, hmem⟩ := (B.mem_exempt x).mp hm
      have hz := h x (Finset.mem_erase.mpr ⟨hxw, hx⟩)
      exact (List.count_eq_zero.mp hz) hmem
    exact ⟨hnot a (by simp), hnot b (by simp)⟩

variable [Nonempty α]

theorem uniform_pair_merger_integral_sum (hk : 0 < k) (a b : α) (hab : a ≠ b) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure.real
      {B | B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      ∑ y : α, ∫ t : ℝ in Ioi 0,
        Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
          Real.exp (-(((({a, b} : Finset α).erase y).card : ℝ) * t)) *
            collisionPhi k t ^ (Fintype.card α - ((({a, b} : Finset α).erase y).card + 1)) := by
  let E := fun y : α => {B : CollisionBlock α k | B.winner = y ∧
    ∀ x ∈ ({a, b} : Finset α).erase y, wordCounts B.history x = 0}
  have he : {B : CollisionBlock α k | B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      ⋃ y, E y := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E]
    constructor
    · intro h
      exact ⟨B.winner, rfl, (B.pair_merge_iff_avoid a b hab).mp h⟩
    · rintro ⟨y, hy, h⟩
      apply (B.pair_merge_iff_avoid a b hab).mpr
      simpa only [hy] using h
  have hd : Pairwise (fun y z => Disjoint (E y) (E z)) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro B hy hz
    exact hyz (hy.1.symm.trans hz.1)
  rw [he, measureReal_iUnion_fintype hd (fun _ => (Set.to_countable _).measurableSet)]
  apply Finset.sum_congr rfl
  intro y _
  have h := uniform_winner_avoid_integral hk y (({a, b} : Finset α).erase y)
    (Finset.notMem_erase y _)
  simpa only [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure, E] using h

theorem uniform_pair_merger_integral (hk : 0 < k) (a b : α) (hab : a ≠ b) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure.real
      {B | B.toCollisionMap.eval a = B.toCollisionMap.eval b} =
      2 * (∫ t : ℝ in Ioi 0,
        Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
          Real.exp (-t) * collisionPhi k t ^ (Fintype.card α - 2)) +
      ((Fintype.card α - 2 : ℕ) : ℝ) * (∫ t : ℝ in Ioi 0,
        Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
          Real.exp (-(2 * t)) * collisionPhi k t ^ (Fintype.card α - 3)) := by
  rw [uniform_pair_merger_integral_sum hk a b hab]
  let f := fun q : ℕ => ∫ t : ℝ in Ioi 0,
    Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-((q : ℝ) * t)) * collisionPhi k t ^ (Fintype.card α - (q + 1))
  have hc : ({a, b} : Finset α).card = 2 := by simp [hab]
  have hf (y : α) : f (({a, b} : Finset α).erase y).card =
      if y ∈ ({a, b} : Finset α) then f 1 else f 2 := by
    by_cases hy : y ∈ ({a, b} : Finset α)
    · rw [Finset.card_erase_of_mem hy, hc, if_pos hy]
    · rw [Finset.erase_eq_of_notMem hy, hc, if_neg hy]
  change (∑ y : α, f (({a, b} : Finset α).erase y).card) = _
  simp_rw [hf]
  rw [Finset.sum_ite]
  have hin : Finset.univ.filter (fun y => y ∈ ({a, b} : Finset α)) = {a, b} := by
    ext y
    simp
  have hout : Finset.univ.filter (fun y => y ∉ ({a, b} : Finset α)) =
      Finset.univ \ ({a, b} : Finset α) := by
    ext y
    simp
  rw [hin, hout]
  simp only [Finset.sum_const, hc, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Nat.cast_ofNat]
  simp [f]

theorem uniformPowerPairMerger_integral (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    uniformPowerPairMerger n k hk =
      2 * (∫ t : ℝ in Ioi 0,
        Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
          Real.exp (-t) * collisionPhi k t ^ (n - 1)) +
      ((n - 1 : ℕ) : ℝ) * (∫ t : ℝ in Ioi 0,
        Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
          Real.exp (-(2 * t)) * collisionPhi k t ^ (n - 2)) := by
  have hab : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have h := uniform_pair_merger_integral hk 0 (Fin.last n) hab
  change uniformPowerPairMerger n k hk = _ at h
  simpa only [Fintype.card_fin, show n + 1 - 2 = n - 1 by omega,
    show n + 1 - 3 = n - 2 by omega] using h

end ProbabilityPowering

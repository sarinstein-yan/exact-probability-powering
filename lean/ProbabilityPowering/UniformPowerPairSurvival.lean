import ProbabilityPowering.ExchangeableContainmentMean
import ProbabilityPowering.PairContraction

set_option autoImplicit false

/-! # Exact pair survival for general-power uniform collision maps -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

local instance powerPairFinsetMeasurable (n : ℕ) : MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem uniformBlock_pair_exempt_probability (n k : ℕ) (hk : 0 < k)
    (a b : Fin (n + 1)) (hab : a ≠ b) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
      {B | a ∈ B.toCollisionMap.exempt ∧ b ∈ B.toCollisionMap.exempt} =
      (∫ B, (B.toCollisionMap.exempt.card : ℝ) * ((B.toCollisionMap.exempt.card : ℝ) - 1)
        ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / (((n : ℝ) + 1) * (n : ℝ)) := by
  let p := collisionBlockLaw (uniformSource n) k hk
  have h := SubsetExchangeable.pair_membership_real
    (uniformBlockExemptLaw (Fin (n + 1)) k hk) (uniformBlockExemptLaw_exchangeable hk) a b hab
  change (p.map (fun B => B.toCollisionMap.exempt)).toMeasure.real {s | a ∈ s ∧ b ∈ s} = _ at h
  rw [Measure.real, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    MeasurableSpace.measurableSet_top] at h
  rw [uniformBlockExemptLaw, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at h
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

theorem uniformBlock_pair_separation_formula (n k : ℕ) (hk : 0 < k)
    (a b : Fin (n + 1)) (hab : a ≠ b) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
      {B | B.toCollisionMap.eval a ≠ B.toCollisionMap.eval b} =
      2 * uniformPowerExemptMass n k hk -
        (∫ B, (B.toCollisionMap.exempt.card : ℝ) * ((B.toCollisionMap.exempt.card : ℝ) - 1)
          ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / (((n : ℝ) + 1) * (n : ℝ)) := by
  have he : {B : CollisionBlock (Fin (n + 1)) k |
      B.toCollisionMap.eval a ≠ B.toCollisionMap.eval b} =
      {B | a ∈ B.toCollisionMap.exempt} ∪ {B | b ∈ B.toCollisionMap.exempt} := by
    ext B
    exact B.toCollisionMap.eval_ne_eval_iff hab
  have hu := measureReal_union_add_inter
    (μ := (collisionBlockLaw (uniformSource n) k hk).toMeasure)
    (s := {B | a ∈ B.toCollisionMap.exempt})
    (t := {B | b ∈ B.toCollisionMap.exempt}) (Set.to_countable _).measurableSet
  rw [uniformBlock_exempt_probability_exact, uniformBlock_exempt_probability_exact] at hu
  change _ + (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
    {B | a ∈ B.toCollisionMap.exempt ∧ b ∈ B.toCollisionMap.exempt} = _ at hu
  rw [uniformBlock_pair_exempt_probability n k hk a b hab] at hu
  rw [he]
  linarith

/-- The singleton-population case is defined by its actual zero separation
probability; no artificial negative or undefined rate is introduced. -/
def uniformPowerPairSurvival (n k : ℕ) (hk : 0 < k) : ℝ :=
  (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
    {B | B.toCollisionMap.eval 0 ≠ B.toCollisionMap.eval (Fin.last n)}

theorem uniformPowerPairSurvival_nonneg (n k : ℕ) (hk : 0 < k) :
    0 ≤ uniformPowerPairSurvival n k hk := measureReal_nonneg

theorem uniformPowerPairSurvival_zero (k : ℕ) (hk : 0 < k) :
    uniformPowerPairSurvival 0 k hk = 0 := by
  simp [uniformPowerPairSurvival, show (Fin.last 0 : Fin 1) = 0 from rfl]

theorem uniformPowerPairSurvival_formula (n k : ℕ) (hk : 0 < k) (hn : 0 < n) :
    uniformPowerPairSurvival n k hk = 2 * uniformPowerExemptMass n k hk -
      (∫ B, (B.toCollisionMap.exempt.card : ℝ) * ((B.toCollisionMap.exempt.card : ℝ) - 1)
        ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) / (((n : ℝ) + 1) * (n : ℝ)) := by
  apply uniformBlock_pair_separation_formula
  intro he
  have h := congrArg Fin.val he
  simp only [Fin.val_zero, Fin.val_last] at h
  omega

theorem uniformBlock_pair_separation_eq (n k : ℕ) (hk : 0 < k)
    (a b : Fin (n + 1)) (hab : a ≠ b) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure
      {B | B.toCollisionMap.eval a ≠ B.toCollisionMap.eval b} =
        ENNReal.ofReal (uniformPowerPairSurvival n k hk) := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    exact hab (Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega))
  rw [uniformPowerPairSurvival_formula n k hk hn,
    ← uniformBlock_pair_separation_formula n k hk a b hab, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem uniformPowerPairSurvival_le_twice_exempt (n k : ℕ) (hk : 0 < k) :
    uniformPowerPairSurvival n k hk ≤ 2 * uniformPowerExemptMass n k hk := by
  by_cases hn : n = 0
  · subst n
    rw [uniformPowerPairSurvival_zero]
    exact mul_nonneg (by norm_num) (uniformPowerExemptMass_nonneg _ _ _)
  · rw [uniformPowerPairSurvival_formula n k hk (Nat.pos_of_ne_zero hn)]
    apply sub_le_self
    apply div_nonneg _ (by positivity)
    apply integral_nonneg
    intro B
    change 0 ≤ (B.toCollisionMap.exempt.card : ℝ) *
      ((B.toCollisionMap.exempt.card : ℝ) - 1)
    rw [← Nat.cast_descFactorial_two]
    exact Nat.cast_nonneg _

theorem uniformPowerPairSurvival_le_rho (n k : ℕ) (hk : 0 < k) :
    uniformPowerPairSurvival n k hk ≤ pairContractionRho k := by
  by_cases he : (0 : Fin (n + 1)) = Fin.last n
  · simp only [uniformPowerPairSurvival, he, ne_eq, not_true_eq_false,
      Set.setOf_false, measureReal_empty]
    exact pairContractionRho_nonneg hk
  · exact ENNReal.toReal_le_of_le_ofReal (pairContractionRho_nonneg hk)
      (block_pair_separation_le (uniformSource n) hk 0 (Fin.last n) he)

theorem uniformPowerPairSurvival_lt_one (n k : ℕ) (hk : 0 < k) :
    uniformPowerPairSurvival n k hk < 1 :=
  (uniformPowerPairSurvival_le_rho n k hk).trans_lt (pairContractionRho_lt_one hk)

theorem tendsto_uniformPowerPairSurvival (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerPairSurvival n k (by omega)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => uniformPowerPairSurvival_nonneg n k (by omega))
    (fun n => uniformPowerPairSurvival_le_twice_exempt n k (by omega))
  simpa only [mul_zero] using (tendsto_uniformPowerExemptMass k hk).const_mul 2

end ProbabilityPowering

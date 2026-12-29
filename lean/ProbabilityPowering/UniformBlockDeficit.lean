import ProbabilityPowering.StoppedMatchingPairs
import ProbabilityPowering.UniformPowerMomentLimit
import Mathlib.Data.Nat.Choose.Cast

set_option autoImplicit false

/-! # The actual seen-set deficit on the collision scale -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem collision_block_choose_lintegral_ne_top (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (∫⁻ B, (B.word.length.choose 2 : ℝ≥0∞) ∂(collisionBlockLaw p k hk).toMeasure) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top
    (n := (Fintype.card α * (k - 1) + 1).choose 2))
  calc
    _ ≤ ∫⁻ _B : CollisionBlock α k,
        ((Fintype.card α * (k - 1) + 1).choose 2 : ℝ≥0∞)
        ∂(collisionBlockLaw p k hk).toMeasure := by
      apply lintegral_mono
      intro B
      change (B.word.length.choose 2 : ℝ≥0∞) ≤
        ((Fintype.card α * (k - 1) + 1).choose 2 : ℝ≥0∞)
      exact_mod_cast Nat.choose_le_choose 2 B.word_length_finite_bound
    _ = _ := by simp

theorem uniform_blockDeficit_real_mean_le (k : ℕ) (hk : 0 < k) :
    (∫ B, ((B.word.length : ℝ) - B.word.toFinset.card)
      ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure) ≤
      (∫ B, (B.word.length : ℝ) * ((B.word.length : ℝ) - 1)
        ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure) /
        (2 * (Fintype.card α : ℝ)) := by
  have h := uniform_blockDeficit_mean_le (α := α) k hk
  have hfinite : (Fintype.card α : ℝ≥0∞)⁻¹ *
      (∫⁻ B, (B.word.length.choose 2 : ℝ≥0∞)
        ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp [Fintype.card_ne_zero]))
      (collision_block_choose_lintegral_ne_top _ k hk)
  have hh := ENNReal.toReal_mono hfinite h
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← integral_toReal (measurable_of_countable _).aemeasurable
      (Eventually.of_forall (fun _ => ENNReal.natCast_lt_top _)),
    ← integral_toReal (measurable_of_countable _).aemeasurable
      (Eventually.of_forall (fun _ => ENNReal.natCast_lt_top _))] at hh
  simp only [ENNReal.toReal_natCast, Nat.cast_choose_two] at hh
  have hsub (B : CollisionBlock α k) :
      ((B.word.length - B.word.toFinset.card : ℕ) : ℝ) =
        (B.word.length : ℝ) - B.word.toFinset.card :=
    Nat.cast_sub B.word.toFinset_card_le
  simp_rw [hsub] at hh
  rw [integral_div] at hh
  convert hh using 1
  ring

end ProbabilityPowering

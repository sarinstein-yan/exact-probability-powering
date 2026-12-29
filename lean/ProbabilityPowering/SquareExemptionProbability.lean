import ProbabilityPowering.SquareExemptionEvent
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

/-! # Exact square exemptions and the uniform pair-separation constant -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

theorem mul_exp_neg_le_inv_exp_one (x : ℝ) :
    x * Real.exp (-x) ≤ 1 / Real.exp 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x - 1)) (Real.exp_pos (-x)).le
  rw [sub_add_cancel, ← Real.exp_add, show x - 1 + -x = -1 by ring] at h
  simpa only [Real.exp_neg, one_div] using h

theorem square_pair_rho_lt_three_quarters : (2 : ℝ) / Real.exp 1 < 3 / 4 := by
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  nlinarith [Real.exp_one_gt_d9]

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem clockedOracle_firstBlock_law (p : PMF α) {k : ℕ} (hk : 0 < k) :
    (clockedOracleLaw p).map (fun z => readCollisionBlock k hk z.1) =
      (collisionBlockLaw p k hk).toMeasure := by
  change (clockedOracleLaw p).map (readCollisionBlock k hk ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_readCollisionBlock hk) measurable_fst, clockedOracleLaw,
    (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).map_eq]
  exact readCollisionBlock_law p hk

/-- The identity holds for every source. The infinite outside-time case uses
toReal infinity = 0; then the completed first block is won by a and a is not
exempt. For p(a)<1 the outside time is finite almost surely. -/
theorem square_exemption_probability_identity (p : PMF α) (a : α) :
    (collisionBlockLaw p 2 (by decide)).toMeasure {B | a ∈ B.toCollisionMap.exempt} =
      ∫⁻ z, ENNReal.ofReal (mass p a * (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toReal *
        Real.exp (-(mass p a * (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toReal)))
        ∂clockedOracleLaw p := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) => readCollisionBlock 2 (by decide) z.1) :=
    (measurable_readCollisionBlock (by decide)).comp measurable_fst
  have hE : MeasurableSet {B : CollisionBlock α 2 | a ∈ B.toCollisionMap.exempt} :=
    (Set.to_countable _).measurableSet
  rw [← clockedOracle_firstBlock_law p (by decide), Measure.map_apply hm hE]
  calc
    _ = clockedOracleLaw p {z | clockLabelProcess a z
        (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toNNReal = 1} := by
      apply measure_congr
      apply eventuallyEq_set.mpr
      have hb : ∀ᵐ z ∂clockedOracleLaw p, blockExists 2 z.1 :=
        (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
          (iidStream_ae_collisionBlock p (by decide))
      have hc : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
        (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
          exponentialClocks_ae_valid
      filter_upwards [hb, hc] with z hz hξ
      exact square_exempt_iff_outside_clock_count (readCollisionBlock 2 (by decide) z.1)
        (readCollisionBlock_mem_prefix (by decide) z.1 hz) hξ a
    _ = _ := clockLabelProcess_outsideTime_one_probability p a 2

theorem square_exemption_probability_le (p : PMF α) (a : α) :
    (collisionBlockLaw p 2 (by decide)).toMeasure {B | a ∈ B.toCollisionMap.exempt} ≤
      ENNReal.ofReal (1 / Real.exp 1) := by
  rw [square_exemption_probability_identity]
  calc
    _ ≤ ∫⁻ _z, ENNReal.ofReal (1 / Real.exp 1) ∂clockedOracleLaw p :=
      lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (mul_exp_neg_le_inv_exp_one _))
    _ = _ := by simp

theorem square_exemption_probability_zero (p : PMF α) (a : α) (ha : p a = 0) :
    (collisionBlockLaw p 2 (by decide)).toMeasure {B | a ∈ B.toCollisionMap.exempt} = 0 := by
  rw [square_exemption_probability_identity]
  simp [mass, ha]

theorem square_pair_separation_probability_le (p : PMF α) {x z : α} (hxz : x ≠ z) :
    (collisionBlockLaw p 2 (by decide)).toMeasure
      {B | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} ≤
      ENNReal.ofReal (2 / Real.exp 1) := by
  have he : {B : CollisionBlock α 2 | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} =
      {B | x ∈ B.toCollisionMap.exempt} ∪ {B | z ∈ B.toCollisionMap.exempt} := by
    ext B
    exact B.toCollisionMap.eval_ne_eval_iff hxz
  rw [he]
  calc
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / Real.exp 1) + ENNReal.ofReal (1 / Real.exp 1) :=
      add_le_add (square_exemption_probability_le p x) (square_exemption_probability_le p z)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

omit [DecidableEq α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem exists_positive_outside_of_ne_one (p : PMF α) (a : α) (ha : p a ≠ 1) :
    ∃ b ∈ (({a} : Set α)ᶜ), p b ≠ 0 := by
  by_contra! hn
  have hpa : p a = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_single a (fun b hb => hn b (by simpa using hb))).symm
  exact ha hpa

omit [Countable α] in
theorem outsideCollisionTime_ae_finite_of_ne_one (p : PMF α) (a : α) (k : ℕ)
    (ha : p a ≠ 1) :
    ∀ᵐ z ∂clockedOracleLaw p, clockedSubcollectionTime k (({a} : Set α)ᶜ) z ≠ ⊤ :=
  clockedSubcollectionTime_ae_finite p k _ (exists_positive_outside_of_ne_one p a ha)

theorem square_exemption_probability_unit (p : PMF α) (a : α) (ha : p a = 1) :
    (collisionBlockLaw p 2 (by decide)).toMeasure {B | a ∈ B.toCollisionMap.exempt} = 0 := by
  have hz : ∀ b ∈ (({a} : Set α)ᶜ), p b = 0 := by
    intro b hb
    rw [p.apply_eq_zero_iff, (p.apply_eq_one_iff a).mp ha]
    exact hb
  have ht := clockedSubcollectionTime_ae_top p (by decide : 0 < 2) (({a} : Set α)ᶜ) hz
  rw [square_exemption_probability_identity]
  calc
    _ = ∫⁻ _z, (0 : ℝ≥0∞) ∂clockedOracleLaw p := by
      apply lintegral_congr_ae
      filter_upwards [ht] with z hz
      simp only [hz, ENNReal.toReal_top, mul_zero, zero_mul, ENNReal.ofReal_zero]
    _ = 0 := by simp

/-- The real-valued integrand in the manuscript's square exemption identity. -/
def squareExemptionKernel (p : PMF α) (a : α) (z : (ℕ → α) × (ℕ → ℝ)) : ℝ :=
  mass p a * (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toReal *
    Real.exp (-(mass p a * (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toReal))

theorem measurable_squareExemptionKernel (p : PMF α) (a : α) :
    Measurable (squareExemptionKernel p a) := by
  have ht : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toReal) :=
    ENNReal.measurable_toReal.comp (measurable_clockedSubcollectionTime 2 _)
  exact (measurable_const.mul ht).mul (measurable_const.mul ht).neg.exp

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem squareExemptionKernel_nonneg (p : PMF α) (a : α) (z : (ℕ → α) × (ℕ → ℝ)) :
    0 ≤ squareExemptionKernel p a z := by
  unfold squareExemptionKernel mass
  positivity

theorem integrable_squareExemptionKernel (p : PMF α) (a : α) :
    Integrable (squareExemptionKernel p a) (clockedOracleLaw p) := by
  apply Integrable.of_bound (measurable_squareExemptionKernel p a).aestronglyMeasurable
    (1 / Real.exp 1)
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_of_nonneg (squareExemptionKernel_nonneg p a z)]
  exact mul_exp_neg_le_inv_exp_one _

theorem square_exemption_probability_real (p : PMF α) (a : α) :
    ((collisionBlockLaw p 2 (by decide)).toMeasure {B | a ∈ B.toCollisionMap.exempt}).toReal =
      ∫ z, squareExemptionKernel p a z ∂clockedOracleLaw p := by
  rw [square_exemption_probability_identity]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (squareExemptionKernel_nonneg p a))
    (measurable_squareExemptionKernel p a).aestronglyMeasurable).symm

end ProbabilityPowering

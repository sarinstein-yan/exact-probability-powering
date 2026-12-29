import ProbabilityPowering.UniformBlockDeficitLimit
import ProbabilityPowering.WeakL1Perturbation
import ProbabilityPowering.UniformWeibullLaw
import ProbabilityPowering.WeakTranslation
import ProbabilityPowering.CollisionImageCard

set_option autoImplicit false

/-! # General-power limits of the actual seen and nonwinning set sizes -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def powerWeibullTail (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((max t 0) ^ k / (k.factorial : ℝ)))

theorem continuous_powerWeibullTail (k : ℕ) : Continuous (powerWeibullTail k) := by
  unfold powerWeibullTail
  fun_prop

theorem powerWeibullLaw_real_Ioi_eq_tail (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (powerWeibullLaw k : Measure ℝ).real (Ioi t) = powerWeibullTail k t := by
  by_cases ht : 0 ≤ t
  · rw [powerWeibullLaw_real_Ioi k hk ht, powerWeibullTail, max_eq_left ht]
  · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
    rw [powerWeibullLaw_real_Ioi_of_nonpos k hk ht', powerWeibullTail, max_eq_right ht',
      zero_pow hk.ne', zero_div, neg_zero, Real.exp_zero]

theorem tendsto_uniformPowerIndexSurvival_all (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    Tendsto (fun n => uniformPowerIndexSurvival n k t) atTop (𝓝 (powerWeibullTail k t)) := by
  by_cases ht : 0 ≤ t
  · simpa only [powerWeibullTail, max_eq_left ht] using tendsto_uniformPowerIndexSurvival k hk ht
  · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
    simpa only [uniformPowerIndexSurvival_of_nonpos _ k (by omega) ht',
      powerWeibullTail, max_eq_right ht', zero_pow (by omega : k ≠ 0), zero_div,
      neg_zero, Real.exp_zero] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))

theorem uniform_blockLength_survival (n k : ℕ) (hk : 0 < k) (t : ℝ) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
      {B | t < (B.word.length : ℝ) / uniformPowerScale n k} = uniformPowerIndexSurvival n k t := by
  rw [measureReal_def, ← readCollisionBlock_law (uniformSource n) hk,
    Measure.map_apply (measurable_readCollisionBlock hk) (Set.to_countable _).measurableSet]
  apply congrArg ENNReal.toReal
  apply measure_congr
  apply eventuallyEq_set.mpr
  filter_upwards [iidStream_ae_collisionBlock (uniformSource n) hk] with ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock k hk ω) ω
    (readCollisionBlock_mem_prefix hk ω hω)
  change (t < ((readCollisionBlock k hk ω).word.length : ℝ) / uniformPowerScale n k) ↔
    t < uniformPowerIndex n k ω
  unfold uniformPowerIndex
  rw [ht]
  rfl

theorem collisionBlock_seen_integrable {α : Type*} [DecidableEq α] [Fintype α]
    (p : PMF α) (k : ℕ) (hk : 0 < k) :
    Integrable (fun B : CollisionBlock α k => (B.word.toFinset.card : ℝ))
      (collisionBlockLaw p k hk).toMeasure := by
  apply (collisionBlock_length_integrable p k hk).mono'
    (measurable_of_countable _).aestronglyMeasurable
  apply Eventually.of_forall
  intro B
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr B.word.toFinset_card_le

def uniformPowerSeenSizeLaw (n k : ℕ) (hk : 0 < k) : ProbabilityMeasure ℝ :=
  ⟨(collisionBlockLaw (uniformSource n) k hk).toMeasure.map
      (fun B => (B.word.toFinset.card : ℝ) / uniformPowerScale n k),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

def uniformPowerExemptSizeLaw (n k : ℕ) (hk : 0 < k) : ProbabilityMeasure ℝ :=
  ⟨(collisionBlockLaw (uniformSource n) k hk).toMeasure.map
      (fun B => (B.toCollisionMap.exempt.card : ℝ) / uniformPowerScale n k),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

theorem tendsto_uniformPowerSeenSurvival (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    Tendsto (fun n => (collisionBlockLaw (uniformSource n) k (by omega)).toMeasure.real
      {B | t < (B.word.toFinset.card : ℝ) / uniformPowerScale n k})
      atTop (𝓝 (powerWeibullTail k t)) := by
  let hk0 : 0 < k := by omega
  apply tendsto_survival_of_ordered_L1
    (fun n => (collisionBlockLaw (uniformSource n) k hk0).toMeasure)
    (fun n B => (B.word.length : ℝ) / uniformPowerScale n k)
    (fun n B => (B.word.toFinset.card : ℝ) / uniformPowerScale n k)
  · intro n B
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr B.word.toFinset_card_le)
      (uniformPowerScale_pos n k).le
  · intro n
    exact ((collisionBlock_length_integrable (uniformSource n) k hk0).div_const _).sub
      ((collisionBlock_seen_integrable (uniformSource n) k hk0).div_const _)
  · simpa only [← sub_div, integral_div, uniformBlockDeficitRatio] using
      tendsto_uniformBlockDeficitRatio k hk0
  · exact continuous_powerWeibullTail k
  · intro s
    simpa only [uniform_blockLength_survival] using tendsto_uniformPowerIndexSurvival_all k hk s

theorem tendsto_uniformPowerSeenSizeLaw (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerSeenSizeLaw n k (by omega)) atTop (𝓝 (powerWeibullLaw k)) := by
  apply probabilityMeasure_tendsto_of_Ioi
  intro t
  have he (n : ℕ) : (uniformPowerSeenSizeLaw n k (by omega) : Measure ℝ).real (Ioi t) =
      (collisionBlockLaw (uniformSource n) k (by omega)).toMeasure.real
        {B | t < (B.word.toFinset.card : ℝ) / uniformPowerScale n k} := by
    change (((collisionBlockLaw (uniformSource n) k (by omega)).toMeasure.map _)
      (Ioi t)).toReal = _
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
    rfl
  simpa only [he, powerWeibullLaw_real_Ioi_eq_tail k (by omega)] using
    tendsto_uniformPowerSeenSurvival k hk t

theorem uniformPowerExemptSizeLaw_eq_translation (n k : ℕ) (hk : 0 < k) :
    uniformPowerExemptSizeLaw n k hk =
      translatedProbability (uniformPowerSeenSizeLaw n k hk) (1 / uniformPowerScale n k) := by
  apply Subtype.ext
  change (collisionBlockLaw (uniformSource n) k hk).toMeasure.map _ =
    ((collisionBlockLaw (uniformSource n) k hk).toMeasure.map _).map _
  rw [Measure.map_map (measurable_id.sub_const _) (measurable_of_countable _)]
  apply Measure.map_congr
  apply Eventually.of_forall
  intro B
  change (B.toCollisionMap.exempt.card : ℝ) / uniformPowerScale n k =
    (B.word.toFinset.card : ℝ) / uniformPowerScale n k - 1 / uniformPowerScale n k
  rw [B.seen_card_eq_exempt_add_one, Nat.cast_add, Nat.cast_one, add_div]
  ring

theorem tendsto_uniformPowerExemptSizeLaw (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerExemptSizeLaw n k (by omega)) atTop (𝓝 (powerWeibullLaw k)) := by
  simp only [uniformPowerExemptSizeLaw_eq_translation]
  exact tendsto_translatedProbability_zero (tendsto_uniformPowerSeenSizeLaw k hk)
    ((tendsto_uniformPowerScale k hk).const_div_atTop 1)

end ProbabilityPowering

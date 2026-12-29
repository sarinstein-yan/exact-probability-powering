import ProbabilityPowering.CollisionExpectation
import ProbabilityPowering.BlockCost

set_option autoImplicit false

/-!
# Label occurrence and distinct-label cost in one collision block

The indicator of requesting an observation depends only on the preceding
prefix. Nonnegative Wald therefore counts occurrences correctly, including
the terminal draw, without assuming the block length and winner independent.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

def labelIndicator (a b : α) : ℝ≥0∞ := if b = a then 1 else 0

theorem sum_labelIndicator_samples (a : α) (ω : ℕ → α) (n : ℕ) :
    (∑ r ∈ Finset.range n, labelIndicator a (ω r)) = (samples ω n).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, samples_succ, List.count_append, Nat.cast_add]
    congr 1
    by_cases h : ω n = a
    · simp [labelIndicator, h]
    · simp [labelIndicator, h]

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] in
theorem lintegral_labelIndicator (p : PMF α) (a : α) :
    (∫⁻ b, labelIndicator a b ∂p.toMeasure) = p a := by
  have he : labelIndicator a = ({a} : Set α).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext b
    by_cases h : b = a <;> simp [labelIndicator, Set.indicator, h]
  rw [he, lintegral_indicator_const (measurableSet_singleton a) 1, one_mul,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

theorem block_occurrence_mean (p : PMF α) {k : ℕ} (hk : 0 < k) (a : α) :
    (∫⁻ B : CollisionBlock α k, (B.word.count a : ℝ≥0∞) ∂(collisionBlockLaw p k hk).toMeasure) =
      p a * meanBlockLength p k hk := by
  calc
    (∫⁻ B : CollisionBlock α k, (B.word.count a : ℝ≥0∞) ∂(collisionBlockLaw p k hk).toMeasure) =
        ∫⁻ ω, ((readCollisionBlock k hk ω).word.count a : ℝ≥0∞) ∂iidStream p := by
      rw [← readCollisionBlock_law p hk,
        lintegral_map (measurable_of_countable (fun B : CollisionBlock α k =>
          (B.word.count a : ℝ≥0∞))) (measurable_readCollisionBlock hk)]
    _ = ∫⁻ ω, stoppedCost (labelIndicator a) (collisionTime k) ω ∂iidStream p := by
      apply lintegral_congr_ae
      filter_upwards [iidStream_ae_collisionBlock p hk] with ω hω
      have hB := readCollisionBlock_mem_prefix hk ω hω
      have ht := collisionTime_eq_block_length (readCollisionBlock k hk ω) ω hB
      have hp := (mem_prefixEvent_iff ω (readCollisionBlock k hk ω).word).mp hB
      rw [stoppedCost_of_eq _ _ ω (readCollisionBlock k hk ω).word.length ht,
        sum_labelIndicator_samples, hp]
    _ = _ := by
      rw [iidStream_lintegral_stoppedCost p (labelIndicator a) (collisionTime_isStoppingTime k),
        lintegral_labelIndicator, ← meanBlockLength_eq_collisionTime p hk]

theorem block_seen_probability_le (p : PMF α) {k : ℕ} (hk : 0 < k) (a : α) :
    (collisionBlockLaw p k hk).toMeasure {B | a ∈ B.word} ≤ p a * meanBlockLength p k hk := by
  let E : Set (CollisionBlock α k) := {B | a ∈ B.word}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  calc
    (collisionBlockLaw p k hk).toMeasure E =
        ∫⁻ B, E.indicator (fun _ => (1 : ℝ≥0∞)) B ∂(collisionBlockLaw p k hk).toMeasure := by
      rw [lintegral_indicator_const hE 1, one_mul]
    _ ≤ ∫⁻ B : CollisionBlock α k, (B.word.count a : ℝ≥0∞)
        ∂(collisionBlockLaw p k hk).toMeasure := by
      apply lintegral_mono
      intro B
      by_cases hB : B ∈ E
      · rw [Set.indicator_of_mem hB]
        change (1 : ℝ≥0∞) ≤ (B.word.count a : ℝ≥0∞)
        have hc : 1 ≤ B.word.count a := List.count_pos_iff.mpr hB
        exact_mod_cast hc
      · rw [Set.indicator_of_notMem hB]
        exact zero_le _
    _ = _ := block_occurrence_mean p hk a

theorem block_exempt_probability_le (p : PMF α) {k : ℕ} (hk : 0 < k) (a : α) :
    (collisionBlockLaw p k hk).toMeasure {B | a ∈ B.toCollisionMap.exempt} ≤
      p a * meanBlockLength p k hk := by
  apply le_trans (measure_mono ?_) (block_seen_probability_le p hk a)
  intro B hB
  have hmem := (B.mem_exempt a).mp hB
  exact List.mem_append_left _ hmem.2

theorem meanBlockLength_bounds (p : PMF α) {k : ℕ} (hk : 0 < k) :
    ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) *
      Real.Gamma (1 + 1 / (k : ℝ)) / collisionScale p k) ≤ meanBlockLength p k hk ∧
      meanBlockLength p k hk ≤ ENNReal.ofReal ((k : ℝ) / collisionScale p k) := by
  rw [meanBlockLength_eq_collisionTime p hk]
  exact collisionTime_mean_bounds p hk

theorem meanBlockLength_ne_top (p : PMF α) {k : ℕ} (hk : 0 < k) :
    meanBlockLength p k hk ≠ ⊤ := by
  rw [meanBlockLength_eq_collisionTime p hk]
  exact collisionTime_mean_ne_top p hk

theorem block_seen_probability_scale_le (p : PMF α) {k : ℕ} (hk : 0 < k) (a : α) :
    (collisionBlockLaw p k hk).toMeasure {B | a ∈ B.word} ≤
      p a * ENNReal.ofReal ((k : ℝ) / collisionScale p k) :=
  (block_seen_probability_le p hk a).trans (by
    simpa only [mul_comm] using mul_le_mul_left (meanBlockLength_bounds p hk).2 (p a))

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem block_distinct_mean_le (p : PMF α) {k : ℕ} (hk : 0 < k) :
    (∫⁻ B : CollisionBlock α k, (B.word.toFinset.card : ℝ≥0∞)
      ∂(collisionBlockLaw p k hk).toMeasure) ≤ meanBlockLength p k hk := by
  apply lintegral_mono
  intro B
  change (B.word.toFinset.card : ℝ≥0∞) ≤ (B.word.length : ℝ≥0∞)
  exact_mod_cast B.word.toFinset_card_le

end ProbabilityPowering

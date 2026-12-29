import ProbabilityPowering.UniformPredictablePairs

set_option autoImplicit false

/-! # The exact stopped matching-pair expectation -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α]

def stoppedMatchingPairs (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) : ℝ≥0∞ :=
  ∑' t, ((samples ω t).count (ω t) : ℝ≥0∞) * requestIndicator τ t ω

def stoppedPairOpportunities (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) : ℝ≥0∞ :=
  ∑' t : ℕ, (t : ℝ≥0∞) * requestIndicator τ t ω

theorem stoppedMatchingPairs_of_eq (τ : (ℕ → α) → WithTop ℕ)
    (ω : ℕ → α) (m : ℕ) (hτ : τ ω = m) :
    stoppedMatchingPairs τ ω = (wordMatchingPairs (samples ω m) : ℝ≥0∞) := by
  unfold stoppedMatchingPairs
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [wordMatchingPairs_samples, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    simp [requestIndicator, hτ, htm]
  · intro t ht
    have hmt : m ≤ t := by simpa using ht
    simp [requestIndicator, hτ, not_lt.mpr hmt]

omit [DecidableEq α] in
theorem stoppedPairOpportunities_of_eq (τ : (ℕ → α) → WithTop ℕ)
    (ω : ℕ → α) (m : ℕ) (hτ : τ ω = m) :
    stoppedPairOpportunities τ ω = (m.choose 2 : ℝ≥0∞) := by
  unfold stoppedPairOpportunities
  rw [tsum_eq_sum (s := Finset.range m)]
  · calc
      (∑ t ∈ Finset.range m, (t : ℝ≥0∞) * requestIndicator τ t ω) =
          ∑ t ∈ Finset.range m, (t : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro t ht
        have htm : t < m := Finset.mem_range.mp ht
        simp [requestIndicator, hτ, htm]
      _ = (m.choose 2 : ℝ≥0∞) := by
        rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
  · intro t ht
    have hmt : m ≤ t := by simpa using ht
    simp [requestIndicator, hτ, not_lt.mpr hmt]

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

theorem measurable_prefix_matching_count (t : ℕ) :
    Measurable (fun ω : ℕ → α => ((samples ω t).count (ω t) : ℝ≥0∞)) :=
  (measurable_of_countable (fun z : List α × α => (z.1.count z.2 : ℝ≥0∞))).comp
    ((measurable_samples_top t).prodMk (measurable_pi_apply t))

theorem collision_matchingPairs_mean (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (∫⁻ B, (wordMatchingPairs B.word : ℝ≥0∞) ∂(collisionBlockLaw p k hk).toMeasure) =
      ∫⁻ ω, stoppedMatchingPairs (collisionTime k) ω ∂iidStream p := by
  rw [← readCollisionBlock_law p hk,
    lintegral_map (measurable_of_countable _) (measurable_readCollisionBlock hk)]
  apply lintegral_congr_ae
  filter_upwards [iidStream_ae_collisionBlock p hk] with ω hω
  have hp := readCollisionBlock_mem_prefix hk ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock k hk ω) ω hp
  rw [stoppedMatchingPairs_of_eq _ _ _ ht, (mem_prefixEvent_iff _ _).mp hp]

theorem collision_pairOpportunities_mean (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (∫⁻ B, (B.word.length.choose 2 : ℝ≥0∞) ∂(collisionBlockLaw p k hk).toMeasure) =
      ∫⁻ ω, stoppedPairOpportunities (collisionTime k) ω ∂iidStream p := by
  rw [← readCollisionBlock_law p hk,
    lintegral_map (measurable_of_countable _) (measurable_readCollisionBlock hk)]
  apply lintegral_congr_ae
  filter_upwards [iidStream_ae_collisionBlock p hk] with ω hω
  have hp := readCollisionBlock_mem_prefix hk ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock k hk ω) ω hp
  rw [stoppedPairOpportunities_of_eq _ _ _ ht]

section Finite
variable [Fintype α] [Nonempty α]

theorem uniform_stoppedMatchingPairs_mean (k : ℕ) :
    (∫⁻ ω, stoppedMatchingPairs (collisionTime k) ω ∂iidStream (PMF.uniformOfFintype α)) =
      (Fintype.card α : ℝ≥0∞)⁻¹ *
        ∫⁻ ω, stoppedPairOpportunities (collisionTime k) ω ∂iidStream (PMF.uniformOfFintype α) := by
  have hr (t : ℕ) := measurable_requestIndicator (collisionTime_isStoppingTime (α := α) k) t
  have hrequest (t : ℕ) :
      (∫⁻ ω, requestIndicator (collisionTime k) t ω ∂iidStream (PMF.uniformOfFintype α)) =
        iidStream (PMF.uniformOfFintype α) {ω | (t : WithTop ℕ) < collisionTime k ω} := by
    have he : requestIndicator (collisionTime (α := α) k) t =
        {ω : ℕ → α | (t : WithTop ℕ) < collisionTime k ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp [requestIndicator, Set.indicator]
    rw [he, lintegral_indicator_const (measurableSet_collisionTime_gt k t) 1, one_mul]
  change (∫⁻ ω : ℕ → α, ∑' t : ℕ,
    ((samples ω t).count (ω t) : ℝ≥0∞) * requestIndicator (collisionTime k) t ω
    ∂iidStream (PMF.uniformOfFintype α)) = _
  rw [lintegral_tsum (fun t =>
    ((measurable_prefix_matching_count t).mul (hr t)).aemeasurable)]
  simp_rw [uniform_lintegral_predictable_matches, div_eq_mul_inv, mul_comm _ (Fintype.card α : ℝ≥0∞)⁻¹,
    mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  change _ = ∫⁻ ω : ℕ → α, ∑' t : ℕ, (t : ℝ≥0∞) * requestIndicator (collisionTime k) t ω
    ∂iidStream (PMF.uniformOfFintype α)
  rw [lintegral_tsum (fun t => ((hr t).const_mul _).aemeasurable)]
  apply tsum_congr
  intro t
  rw [lintegral_const_mul _ (hr t), hrequest]

theorem uniform_blockMatchingPairs_mean (k : ℕ) (hk : 0 < k) :
    (∫⁻ B, (wordMatchingPairs B.word : ℝ≥0∞)
      ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * ∫⁻ B, (B.word.length.choose 2 : ℝ≥0∞)
        ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure := by
  rw [collision_matchingPairs_mean, collision_pairOpportunities_mean,
    uniform_stoppedMatchingPairs_mean]

theorem uniform_blockDeficit_mean_le (k : ℕ) (hk : 0 < k) :
    (∫⁻ B, ((B.word.length - B.word.toFinset.card : ℕ) : ℝ≥0∞)
      ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure) ≤
      (Fintype.card α : ℝ≥0∞)⁻¹ * ∫⁻ B, (B.word.length.choose 2 : ℝ≥0∞)
        ∂(collisionBlockLaw (PMF.uniformOfFintype α) k hk).toMeasure := by
  rw [← uniform_blockMatchingPairs_mean k hk]
  apply lintegral_mono
  intro B
  change ((B.word.length - B.word.toFinset.card : ℕ) : ℝ≥0∞) ≤
    (wordMatchingPairs B.word : ℝ≥0∞)
  exact_mod_cast length_sub_distinct_le_matchingPairs B.word

end Finite
end ProbabilityPowering

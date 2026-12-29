import ProbabilityPowering.MatchingPairs
import ProbabilityPowering.PredictableCost
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false

/-! # The fresh observation's matching count before the stopping draw -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

omit [DecidableEq α] in
theorem iidStream_lintegral_prefix_next (p : PMF α) (n : ℕ)
    (f : List α → α → ℝ≥0∞) :
    (∫⁻ ω, f (samples ω n) (ω n) ∂iidStream p) =
      ∫⁻ ω, ∫⁻ a, f (samples ω n) a ∂p.toMeasure ∂iidStream p := by
  have hf : Measurable (fun z : List α × α => f z.1 z.2) := measurable_of_countable _
  have hs : Measurable (fun ω : ℕ → α => samples ω n) := measurable_samples_top n
  have hc : Measurable (fun ω : ℕ → α => ω n) := measurable_pi_apply n
  have hi := (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hc.aemeasurable).mp
    (iidStream_coordinate_indep_samples p n).symm
  have he : (iidStream p).map (fun ω : ℕ → α => ω n) = p.toMeasure := by
    rw [iidStream, Measure.infinitePi_map_eval]
  rw [← lintegral_map hf (hs.prodMk hc), hi, he, lintegral_prod _ hf.aemeasurable,
    lintegral_map (measurable_of_countable _) hs]

section Finite
variable [Fintype α] [Nonempty α]

omit [Countable α] in
theorem uniform_lintegral_count (w : List α) :
    (∫⁻ a, (w.count a : ℝ≥0∞) ∂(PMF.uniformOfFintype α).toMeasure) =
      (w.length : ℝ≥0∞) / Fintype.card α := by
  rw [lintegral_fintype]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ← Finset.sum_mul]
  have he : (∑ a : α, (w.count a : ℝ≥0∞)) = w.length := by
    exact_mod_cast sum_wordCounts w
  rw [he, div_eq_mul_inv]

theorem uniform_lintegral_predictable_matches (k t : ℕ) :
    (∫⁻ ω, ((samples ω t).count (ω t) : ℝ≥0∞) * requestIndicator (collisionTime k) t ω
      ∂iidStream (PMF.uniformOfFintype α)) =
      (t : ℝ≥0∞) / Fintype.card α *
        iidStream (PMF.uniformOfFintype α) {ω | (t : WithTop ℕ) < collisionTime k ω} := by
  let f : List α → α → ℝ≥0∞ := fun w a =>
    if ∀ b, w.count b < k then (w.count a : ℝ≥0∞) else 0
  have he (ω : ℕ → α) :
      ((samples ω t).count (ω t) : ℝ≥0∞) * requestIndicator (collisionTime k) t ω =
        f (samples ω t) (ω t) := by
    simp only [requestIndicator, f, collisionTime_gt_iff]
    split_ifs <;> simp
  simp_rw [he]
  rw [iidStream_lintegral_prefix_next]
  have hint (ω : ℕ → α) : (∫⁻ a, f (samples ω t) a ∂(PMF.uniformOfFintype α).toMeasure) =
      {ω : ℕ → α | (t : WithTop ℕ) < collisionTime k ω}.indicator
        (fun _ => (t : ℝ≥0∞) / Fintype.card α) ω := by
    by_cases h : ∀ b, (samples ω t).count b < k
    · have ht : ω ∈ {ω : ℕ → α | (t : WithTop ℕ) < collisionTime k ω} :=
        (collisionTime_gt_iff k t ω).mpr h
      simp only [f, if_pos h, uniform_lintegral_count, samples_length, Set.indicator_of_mem ht]
    · have ht : ω ∉ {ω : ℕ → α | (t : WithTop ℕ) < collisionTime k ω} :=
        fun ht => h ((collisionTime_gt_iff k t ω).mp ht)
      simp only [f, if_neg h, lintegral_const, zero_mul, Set.indicator_of_notMem ht]
  simp_rw [hint]
  exact lintegral_indicator_const (measurableSet_collisionTime_gt k t) _

end Finite
end ProbabilityPowering

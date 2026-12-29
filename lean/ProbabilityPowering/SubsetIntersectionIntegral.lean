import ProbabilityPowering.UniformSubsetOracle
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

/-! # The exact intersection probability as an integral on the actual oracle -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

local instance subsetIntegralMeasurable : MeasurableSpace (Finset α) := ⊤

theorem independentSubsetPairLaw_toMeasure (p q : PMF (Finset α)) :
    (independentSubsetPairLaw p q).toMeasure = p.toMeasure.prod q.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨s, t⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    independentSubsetPairLaw_apply, ← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

omit [DecidableEq α] in
/-- Integration against the cardinality law is an exact pushforward identity. -/
theorem subsetCard_lintegral (p : PMF (Finset α)) (f : ℕ → ℝ≥0∞) :
    (∫⁻ s, f s.card ∂p.toMeasure) = ∑' a, p.map Finset.card a * f a := by
  rw [← lintegral_map (measurable_of_countable f) (measurable_of_countable Finset.card),
    PMF.toMeasure_map Finset.card p (measurable_of_countable Finset.card), lintegral_countable']
  apply tsum_congr
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

theorem independentSubsetPairLaw_card_lintegral (p q : PMF (Finset α))
    (f : ℕ → ℕ → ℝ≥0∞) :
    (∫⁻ st, f st.1.card st.2.card ∂(independentSubsetPairLaw p q).toMeasure) =
      ∑' a : ℕ, ∑' b : ℕ, p.map Finset.card a * q.map Finset.card b * f a b := by
  rw [independentSubsetPairLaw_toMeasure,
    lintegral_prod _ (measurable_of_countable _).aemeasurable]
  simp_rw [subsetCard_lintegral]
  rw [subsetCard_lintegral p (fun a => ∑' b, q.map Finset.card b * f a b)]
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  rw [mul_assoc]

theorem independentSubsetPairLaw_disjoint_lintegral (p q : PMF (Finset α))
    (hq : SubsetExchangeable q) :
    (independentSubsetPairLaw p q).toMeasure {st | Disjoint st.1 st.2} =
      ∫⁻ st, hypergeometricAvoidance (Fintype.card α) st.1.card st.2.card
        ∂(independentSubsetPairLaw p q).toMeasure := by
  rw [independentSubsetPairLaw_card_lintegral]
  exact independentSubsetPairLaw_disjoint_probability p q hq

variable [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] {k : ℕ}

theorem uniform_oracleSeenExemptPair_disjoint_lintegral (hk : 0 < k) :
    iidStream (PMF.uniformOfFintype α)
      {ω | Disjoint (oracleSeenExemptPair k hk ω).1 (oracleSeenExemptPair k hk ω).2} =
      ∫⁻ ω, hypergeometricAvoidance (Fintype.card α)
        (oracleSeenExemptPair k hk ω).1.card (oracleSeenExemptPair k hk ω).2.card
        ∂iidStream (PMF.uniformOfFintype α) := by
  have hi := independentSubsetPairLaw_disjoint_lintegral
    (uniformBlockSeenLaw α k hk) (uniformBlockExemptLaw α k hk)
    (uniformBlockExemptLaw_exchangeable hk)
  rw [← uniform_oracleSeenExemptPair_law hk,
    Measure.map_apply (measurable_oracleSeenExemptPair hk) (Set.to_countable _).measurableSet,
    lintegral_map (measurable_of_countable _) (measurable_oracleSeenExemptPair hk)] at hi
  exact hi

/-- The real-valued integral is justified because every hypergeometric factor is finite. -/
theorem uniform_oracleSeenExemptPair_disjoint_integral (hk : 0 < k) :
    (iidStream (PMF.uniformOfFintype α)).real
      {ω | Disjoint (oracleSeenExemptPair k hk ω).1 (oracleSeenExemptPair k hk ω).2} =
      ∫ ω, (hypergeometricAvoidance (Fintype.card α)
        (oracleSeenExemptPair k hk ω).1.card (oracleSeenExemptPair k hk ω).2.card).toReal
        ∂iidStream (PMF.uniformOfFintype α) := by
  rw [Measure.real, uniform_oracleSeenExemptPair_disjoint_lintegral hk]
  symm
  apply integral_toReal
  · exact ((measurable_of_countable (fun st : Finset α × Finset α =>
      hypergeometricAvoidance (Fintype.card α) st.1.card st.2.card)).comp
        (measurable_oracleSeenExemptPair hk)).aemeasurable
  · exact Filter.Eventually.of_forall (fun _ =>
      lt_top_iff_ne_top.mpr (hypergeometricAvoidance_ne_top _ _ _))

end ProbabilityPowering

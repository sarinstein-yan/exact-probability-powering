import ProbabilityPowering.ExchangeableSubsets
import ProbabilityPowering.UniformPowerSeenMean

set_option autoImplicit false

/-! # A fixed label's exact nonwinning-set probability

Exchangeability turns the expectation of the set cardinality into the
membership probability. No independence within a collision block is used.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance exemptMembershipMeasurable : MeasurableSpace (Finset α) := ⊤

theorem SubsetExchangeable.membership_probability_eq (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (a b : α) :
    p.toMeasure {s | a ∈ s} = p.toMeasure {s | b ∈ s} := by
  have h := congrArg (fun q : PMF (Finset α) => q.toMeasure {s | a ∈ s})
    (hp (Equiv.swap a b))
  dsimp only at h
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    MeasurableSpace.measurableSet_top] at h
  have he : (Equiv.swap a b).finsetCongr ⁻¹' {s : Finset α | a ∈ s} = {s | b ∈ s} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Equiv.finsetCongr_apply,
      Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, he⟩
      have hb : x = b := by
        have h' := congrArg (Equiv.swap a b) he
        simpa using h'
      simpa only [hb] using hx
    · intro hb
      exact ⟨b, hb, Equiv.swap_apply_right a b⟩
  rw [he] at h
  exact h.symm

theorem SubsetExchangeable.card_integral (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (a : α) :
    (∫ s, (s.card : ℝ) ∂p.toMeasure) =
      (Fintype.card α : ℝ) * p.toMeasure.real {s | a ∈ s} := by
  have he (s : Finset α) : (s.card : ℝ) =
      ∑ b : α, ({t : Finset α | b ∈ t}).indicator (fun _ => (1 : ℝ)) s := by
    simp [Set.indicator]
  simp_rw [he]
  rw [integral_finset_sum _ (fun b _ =>
    (integrable_const (1 : ℝ)).indicator MeasurableSpace.measurableSet_top)]
  simp_rw [integral_indicator_const (1 : ℝ) MeasurableSpace.measurableSet_top,
    smul_eq_mul, mul_one]
  have hreal (b : α) : p.toMeasure.real {s | b ∈ s} = p.toMeasure.real {s | a ∈ s} :=
    congrArg ENNReal.toReal (hp.membership_probability_eq p b a)
  simp_rw [hreal]
  simp

theorem SubsetExchangeable.membership_real (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (a : α) :
    p.toMeasure.real {s | a ∈ s} = (∫ s, (s.card : ℝ) ∂p.toMeasure) / Fintype.card α := by
  letI : Nonempty α := ⟨a⟩
  rw [hp.card_integral p a]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne')).symm

theorem uniformBlock_exempt_probability_exact (n k : ℕ) (hk : 0 < k)
    (a : Fin (n + 1)) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure.real
      {B | a ∈ B.toCollisionMap.exempt} = uniformPowerExemptMass n k hk := by
  let p := collisionBlockLaw (uniformSource n) k hk
  have hp := SubsetExchangeable.membership_real
    (uniformBlockExemptLaw (Fin (n + 1)) k hk) (uniformBlockExemptLaw_exchangeable hk) a
  change (p.map (fun B => B.toCollisionMap.exempt)).toMeasure.real {s | a ∈ s} = _ at hp
  rw [Measure.real, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    MeasurableSpace.measurableSet_top] at hp
  rw [uniformBlockExemptLaw, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at hp
  simpa only [uniformPowerExemptMass, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hp

theorem uniformPowerExemptMass_nonneg (n k : ℕ) (hk : 0 < k) :
    0 ≤ uniformPowerExemptMass n k hk := by
  rw [← uniformBlock_exempt_probability_exact n k hk (0 : Fin (n + 1))]
  exact measureReal_nonneg

theorem uniformBlock_exempt_probability_eq_ofReal (n k : ℕ) (hk : 0 < k)
    (a : Fin (n + 1)) :
    (collisionBlockLaw (uniformSource n) k hk).toMeasure
      {B | a ∈ B.toCollisionMap.exempt} = ENNReal.ofReal (uniformPowerExemptMass n k hk) := by
  rw [← uniformBlock_exempt_probability_exact n k hk a, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ProbabilityPowering

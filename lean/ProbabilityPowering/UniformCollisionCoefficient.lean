import ProbabilityPowering.FiniteCollisionTail
import ProbabilityPowering.FiniteCountPolynomial
import ProbabilityPowering.MultinomialCounts
import ProbabilityPowering.UniformBlockSymmetry

set_option autoImplicit false

/-! # The exact coefficient formula for the uniform first-collision mean

Bounded count vectors describe the actual IID no-collision event. Their
multinomial probabilities give the truncated exponential coefficient.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical Polynomial
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem iidCountLaw_bounded_probability (p : PMF α) (k j : ℕ) :
    (iidCountLaw p j).toOuterMeasure {g | ∀ a, g a < k} =
      ∑ g ∈ Fintype.piFinset (fun _ : α => Finset.range k), iidCountLaw p j g := by
  let s := Fintype.piFinset (fun _ : α => Finset.range k)
  have hs (g : α → ℕ) : g ∈ s ↔ ∀ a, g a < k := by
    simp only [s, Fintype.mem_piFinset, Finset.mem_range]
  rw [PMF.toOuterMeasure_apply]
  calc
    _ = ∑ g ∈ s, ({g : α → ℕ | ∀ a, g a < k}).indicator (iidCountLaw p j) g := by
      apply tsum_eq_sum
      intro g hg
      exact Set.indicator_of_notMem
        (show g ∉ {g : α → ℕ | ∀ a, g a < k} from fun h => hg ((hs g).mpr h)) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g hg
      exact Set.indicator_of_mem (show g ∈ {g : α → ℕ | ∀ a, g a < k} from (hs g).mp hg) _

variable [Nonempty α]

omit [DecidableEq α] in
theorem uniform_countWeight (g : α → ℕ) :
    countWeight (PMF.uniformOfFintype α) g =
      ((Fintype.card α : ℝ)⁻¹) ^ (∑ a, g a) * ∏ a, ((g a).factorial : ℝ)⁻¹ := by
  simp only [countWeight, mass, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem uniform_iidCountLaw_bounded_coefficient (k j : ℕ) :
    ((iidCountLaw (PMF.uniformOfFintype α) j).toOuterMeasure {g | ∀ a, g a < k}).toReal =
      (j.factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ j *
        (truncatedExponential k ^ Fintype.card α).coeff j := by
  rw [iidCountLaw_bounded_probability,
    ENNReal.toReal_sum (fun g _ => (iidCountLaw (PMF.uniformOfFintype α) j).apply_ne_top g),
    truncatedExponential, finiteCountPolynomial_pow_card_coeff (ι := α), Finset.mul_sum]
  apply Finset.sum_congr
  · ext g
    simp only [Fintype.mem_piFinset]
  intro g _
  by_cases hg : (∑ a, g a) = j
  · rw [if_pos hg]
    change mass (iidCountLaw (PMF.uniformOfFintype α) j) g = _
    rw [iidCountLaw_mass _ j g hg, uniform_countWeight, hg]
    ring
  · rw [if_neg hg, mul_zero, iidCountLaw_apply_eq_zero _ j g hg, ENNReal.toReal_zero]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Nonempty α] in
theorem collisionTime_tail_eq_iidCounts (p : PMF α) (k j : ℕ) :
    iidStream p {ω | (j : WithTop ℕ) < collisionTime k ω} =
      (iidCountLaw p j).toOuterMeasure {g | ∀ a, g a < k} := by
  rw [collisionTime_tail_eq_iidList, iidCountLaw, PMF.toOuterMeasure_map_apply]
  rfl

theorem uniform_collisionTime_tail_coefficient (k j : ℕ) :
    (iidStream (PMF.uniformOfFintype α) {ω | (j : WithTop ℕ) < collisionTime k ω}).toReal =
      (j.factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ j *
        (truncatedExponential k ^ Fintype.card α).coeff j := by
  rw [collisionTime_tail_eq_iidCounts, uniform_iidCountLaw_bounded_coefficient]

/-- The paper's finite coefficient formula for the actual inclusive collision mean. -/
theorem uniform_meanCollisionTime_coefficient (k : ℕ) :
    meanCollisionTime (PMF.uniformOfFintype α) k =
      ∑ j ∈ Finset.range (Fintype.card α * (k - 1) + 1),
        (j.factorial : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ j *
          (truncatedExponential k ^ Fintype.card α).coeff j := by
  rw [finite_meanCollisionTime_eq_sum]
  exact Finset.sum_congr rfl (fun j _ => uniform_collisionTime_tail_coefficient k j)

theorem uniform_meanBlockLength_coefficient (k : ℕ) (hk : 0 < k) :
    (meanBlockLength (PMF.uniformOfFintype α) k hk).toReal =
      ∑ j ∈ Finset.range (Fintype.card α * (k - 1) + 1),
        (j.factorial : ℝ) / (Fintype.card α : ℝ) ^ j *
          (truncatedExponential k ^ Fintype.card α).coeff j := by
  rw [meanBlockLength_eq_collisionTime]
  change meanCollisionTime (PMF.uniformOfFintype α) k = _
  rw [uniform_meanCollisionTime_coefficient]
  simp only [div_eq_mul_inv, inv_pow]

theorem truncatedExponential_eq_sum (k : ℕ) :
    truncatedExponential k = ∑ r ∈ Finset.range k,
      Polynomial.C ((r.factorial : ℝ)⁻¹) * Polynomial.X ^ r := by
  simp only [truncatedExponential, finiteCountPolynomial, Polynomial.C_mul_X_pow_eq_monomial]

theorem positiveTruncatedExponential_eq_sum (k : ℕ) :
    positiveTruncatedExponential k = ∑ r ∈ Finset.Icc 1 (k - 1),
      Polynomial.C ((r.factorial : ℝ)⁻¹) * Polynomial.X ^ r := by
  simp only [positiveTruncatedExponential, finiteCountPolynomial, Polynomial.C_mul_X_pow_eq_monomial]

end ProbabilityPowering

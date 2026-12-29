import ProbabilityPowering.SubsetIntersectionMoments

set_option autoImplicit false

/-! # Real conditional falling-factorial moments

The nonzero size-event condition makes the ratio an actual conditional
expectation. Moment orders are at most the finite population size; larger
orders vanish and cannot be expressed by division by a zero falling factorial.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical

theorem mul_prod_div_eq_prod_div_pow {m : ℕ} (hm : 0 < m)
    (a : ℝ) (ha : a ≠ 0) (b : Fin m → ℝ) :
    a * ∏ i, (b i / a) = (∏ i, b i) / a ^ (m - 1) := by
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm' : m = (m - 1) + 1 := by omega
  have hpow : a ^ m = a ^ (m - 1) * a := by
    calc
      a ^ m = a ^ ((m - 1) + 1) := congrArg (a ^ ·) hm'
      _ = _ := pow_succ _ _
  rw [hpow]
  field_simp

theorem factorial_choose_product_identity {m : ℕ} (hm : 0 < m)
    (N r : ℕ) (hr : r ≤ N) (d : Fin m → ℕ) :
    (r.factorial : ℝ) * (Nat.choose N r : ℝ) *
      ∏ i, ((Nat.choose (d i) r : ℝ) / (Nat.choose N r : ℝ)) =
      (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
        (Nat.descFactorial N r : ℝ) ^ (m - 1) := by
  have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hn : (Nat.choose N r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have hdf : (Nat.descFactorial N r : ℝ) ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact mul_ne_zero hf hn
  have hratio (i : Fin m) :
      (Nat.choose (d i) r : ℝ) / (Nat.choose N r : ℝ) =
        (Nat.descFactorial (d i) r : ℝ) / (Nat.descFactorial N r : ℝ) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    field_simp
  simp_rw [hratio]
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact mul_prod_div_eq_prod_div_pow hm _ hdf _

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance subsetFactorialMeasurableSpace : MeasurableSpace (Finset α) := ⊤

theorem independentSubsetVector_conditional_choose_real {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α) (r : ℕ)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫ s, (if ∀ i, (s i).card = d i then
      (Nat.choose (subsetVectorIntersection s).card r : ℝ) else 0)
        ∂independentSubsetVectorMeasure p) /
      (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} =
        (Nat.choose (Fintype.card α) r : ℝ) *
          ∏ i, ((Nat.choose (d i) r : ℝ) / (Nat.choose (Fintype.card α) r : ℝ)) := by
  have h := congrArg ENNReal.toReal
    (independentSubsetVector_conditional_choose p hp d hd r hpos)
  have hlt : ∀ᵐ s ∂independentSubsetVectorMeasure p,
      (if ∀ i, (s i).card = d i then
        (Nat.choose (subsetVectorIntersection s).card r : ℝ≥0∞) else 0) < ⊤ := by
    apply Eventually.of_forall
    intro s
    split_ifs <;> simp
  rw [ENNReal.toReal_div,
    ← integral_toReal (measurable_of_countable _).aemeasurable hlt] at h
  simpa only [apply_ite ENNReal.toReal, ENNReal.toReal_natCast, ENNReal.toReal_zero,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_div, measureReal_def] using h

theorem independentSubsetVector_conditional_factorial {m : ℕ} (hm : 0 < m)
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (r : ℕ) (hr : r ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) :
    (∫ s, (if ∀ i, (s i).card = d i then
      (Nat.descFactorial (subsetVectorIntersection s).card r : ℝ) else 0)
        ∂independentSubsetVectorMeasure p) /
      (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} =
        (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
          (Nat.descFactorial (Fintype.card α) r : ℝ) ^ (m - 1) := by
  have he (s : Fin m → Finset α) :
      (if ∀ i, (s i).card = d i then
        (Nat.descFactorial (subsetVectorIntersection s).card r : ℝ) else 0) =
      (r.factorial : ℝ) * (if ∀ i, (s i).card = d i then
        (Nat.choose (subsetVectorIntersection s).card r : ℝ) else 0) := by
    split_ifs <;> simp [Nat.descFactorial_eq_factorial_mul_choose]
  simp_rw [he]
  rw [integral_const_mul, mul_div_assoc,
    independentSubsetVector_conditional_choose_real p hp d hd r hpos, ← mul_assoc]
  exact factorial_choose_product_identity hm _ _ hr d

end ProbabilityPowering

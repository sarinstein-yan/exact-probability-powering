import ProbabilityPowering.ShiftedBonferroni
import ProbabilityPowering.PoissonZeroLimit
import Mathlib.Probability.Distributions.Poisson

set_option autoImplicit false

/-! # Every conditional intersection mass converges to the Poisson mass

Shifted finite Bonferroni inequalities prove the complete list of mass
limits without invoking determinacy of a mixture by its moments.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

def intersectionPointBonferroniSum {m : ℕ} (N : ℕ) (d : Fin m → ℕ) (j t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
    intersectionBinomialMoment N d (j + r)

variable {α : Type*} [DecidableEq α] [Fintype α]
local instance intersectionPoissonMassMeasurableSpace : MeasurableSpace (Finset α) := ⊤

theorem independentSubsetVector_conditional_point_bonferroni {m : ℕ}
    (p : Fin m → PMF (Finset α)) (hp : ∀ i, SubsetExchangeable (p i))
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ Fintype.card α)
    (hpos : independentSubsetVectorMeasure p {s | ∀ i, (s i).card = d i} ≠ 0) (j t : ℕ) :
    intersectionPointBonferroniSum (Fintype.card α) d j (2 * t + 1) ≤
      (independentSubsetVectorMeasure p).real
        {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = j} /
        (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} ∧
    (independentSubsetVectorMeasure p).real
        {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = j} /
        (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i} ≤
      intersectionPointBonferroniSum (Fintype.card α) d j (2 * t) := by
  have h := finite_conditional_point_bonferroni (independentSubsetVectorMeasure p)
    {s | ∀ i, (s i).card = d i} (fun s => (subsetVectorIntersection s).card) j t
  have hm (r : ℕ) : conditionalChooseMoment (independentSubsetVectorMeasure p)
      {s | ∀ i, (s i).card = d i} (fun s => (subsetVectorIntersection s).card) r =
      intersectionBinomialMoment (Fintype.card α) d r := by
    simpa only [conditionalChooseMoment, intersectionBinomialMoment, Set.mem_setOf_eq] using
      independentSubsetVector_conditional_choose_real p hp d hd r hpos
  simp_rw [hm] at h
  exact h

theorem shifted_poisson_coefficient (rate : ℝ) (j r : ℕ) :
    (Nat.choose (j + r) j : ℝ) * (rate ^ (j + r) / ((j + r).factorial : ℝ)) =
      (rate ^ j / (j.factorial : ℝ)) * (rate ^ r / (r.factorial : ℝ)) := by
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hjr : ((j + r).factorial : ℝ) ≠ 0 := by exact_mod_cast (j + r).factorial_ne_zero
  have hc : (Nat.choose (j + r) j : ℝ) / ((j + r).factorial : ℝ) =
      1 / ((j.factorial : ℝ) * (r.factorial : ℝ)) := by
    apply (div_eq_div_iff hjr (mul_ne_zero hj hr)).2
    simpa only [one_mul, ← mul_assoc] using
      (show (Nat.choose (j + r) j : ℝ) * (j.factorial : ℝ) * (r.factorial : ℝ) =
        ((j + r).factorial : ℝ) by
          have h := Nat.choose_mul_factorial_mul_factorial (n := j + r) (k := j) (by omega)
          rw [Nat.add_sub_cancel_left] at h
          exact_mod_cast h)
  calc
    _ = ((Nat.choose (j + r) j : ℝ) / ((j + r).factorial : ℝ)) * rate ^ (j + r) := by ring
    _ = _ := by rw [hc, pow_add]; ring

theorem tendsto_intersectionPointBonferroniSum (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i)))
    (j t : ℕ) : Tendsto (fun n => intersectionPointBonferroniSum (n + 1) (d n) j t) atTop
      (𝓝 (((∏ i, x i) ^ j / (j.factorial : ℝ)) * poissonBonferroniSum (∏ i, x i) t)) := by
  have h := tendsto_finset_sum (Finset.range (t + 1)) (fun r _ =>
    (tendsto_intersectionBinomialMoment k hk d x hx hd (j + r)).const_mul
      ((-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ)))
  have he : (∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
      ((∏ i, x i) ^ (j + r) / ((j + r).factorial : ℝ))) =
      ((∏ i, x i) ^ j / (j.factorial : ℝ)) * poissonBonferroniSum (∏ i, x i) t := by
    unfold poissonBonferroniSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_assoc, shifted_poisson_coefficient]
    ring
  rw [he] at h
  exact h

def conditionalIntersectionPoint {k : ℕ} (n : ℕ)
    (p : Fin k → PMF (Finset (Fin (n + 1)))) (d : Fin k → ℕ) (j : ℕ) : ℝ :=
  (independentSubsetVectorMeasure p).real
    {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = j} /
    (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i}

theorem tendsto_conditionalIntersectionPoint (k : ℕ) (hk : 2 ≤ k)
    (p : (n : ℕ) → Fin k → PMF (Finset (Fin (n + 1))))
    (hp : ∀ n i, SubsetExchangeable (p n i))
    (d : ℕ → Fin k → ℕ) (hsize : ∀ n i, d n i ≤ n + 1)
    (hpos : ∀ᶠ n in atTop,
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i)))
    (j : ℕ) : Tendsto (fun n => conditionalIntersectionPoint n (p n) (d n) j) atTop
      (𝓝 (Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ))) := by
  have hlim := (tendsto_poissonBonferroniSum (∏ i, x i)).const_mul
    ((∏ i, x i) ^ j / (j.factorial : ℝ))
  have he : ((∏ i, x i) ^ j / (j.factorial : ℝ)) * Real.exp (-(∏ i, x i)) =
      Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ) := by ring
  rw [he] at hlim
  apply tendsto_of_bonferroni_sandwich
    (fun n t => intersectionPointBonferroniSum (n + 1) (d n) j t)
    (fun n => conditionalIntersectionPoint n (p n) (d n) j)
    (fun t => ((∏ i, x i) ^ j / (j.factorial : ℝ)) * poissonBonferroniSum (∏ i, x i) t) _
    (tendsto_intersectionPointBonferroniSum k hk d x hx hd j) hlim
  intro t
  filter_upwards [hpos] with n hn
  simpa only [Fintype.card_fin] using
    independentSubsetVector_conditional_point_bonferroni (p n) (hp n) (d n)
      (fun i => by simpa only [Fintype.card_fin] using hsize n i) hn j t

end ProbabilityPowering

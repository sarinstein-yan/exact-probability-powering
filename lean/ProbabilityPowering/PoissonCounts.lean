import ProbabilityPowering.PoissonProduct
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false

/-!
# Independent Poisson counts on countable label sets

At each fixed nonnegative time, every label has an independent Poisson count
of mean rate times time. The no-collision event requires every count to be
strictly below the threshold. This module proves its product formula and
survival bounds. A construction relating these counts to marked oracle
interarrival clocks is a separate requirement.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

theorem poissonMeasure_below (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r {n : ℕ | n < k} = ENNReal.ofReal (collisionPhi k r) := by
  have he : {n : ℕ | n < k} = (Finset.range k : Set ℕ) := by ext n; simp
  rw [he, ← sum_measure_singleton]
  simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (∑ n ∈ Finset.range k, ENNReal.ofReal (poissonPMFReal r n)) = _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => poissonPMFReal_nonneg)]
  congr 1
  simp [collisionPhi, expPartial, Finset.mul_sum, poissonPMFReal, mul_div_assoc]

def poissonCountsLaw {ι : Type*} (rate : ι → ℝ≥0) (t : ℝ≥0) : Measure (ι → ℕ) :=
  Measure.infinitePi (fun i => poissonMeasure (rate i * t))

instance {ι : Type*} (rate : ι → ℝ≥0) (t : ℝ≥0) :
    IsProbabilityMeasure (poissonCountsLaw rate t) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun i => poissonMeasure (rate i * t))))

def poissonNoCollision {ι : Type*} (k : ℕ) : Set (ι → ℕ) := {n | ∀ i, n i < k}

variable {ι : Type*} [Countable ι]

theorem measurableSet_poissonNoCollision (k : ℕ) :
    MeasurableSet (poissonNoCollision (ι := ι) k) := by
  have he : poissonNoCollision (ι := ι) k =
      Set.univ.pi (fun _ : ι => {n : ℕ | n < k}) := by ext n; simp [poissonNoCollision]
  rw [he]
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_lt measurable_id measurable_const)

theorem poissonCounts_noCollision_product (rate : ι → ℝ≥0) (t : ℝ≥0) (k : ℕ) :
    poissonCountsLaw rate t (poissonNoCollision k) =
      ∏' i, ENNReal.ofReal (collisionPhi k ((rate i : ℝ) * t)) := by
  have he : poissonNoCollision (ι := ι) k =
      Set.univ.pi (fun _ : ι => {n : ℕ | n < k}) := by ext n; simp [poissonNoCollision]
  have hm : ∀ _ : ι, MeasurableSet {n : ℕ | n < k} :=
    fun _ => measurableSet_lt measurable_id measurable_const
  rw [poissonCountsLaw, he, Measure.infinitePi_pi_univ _ hm]
  simp only [poissonMeasure_below, NNReal.coe_mul]

theorem poissonCounts_noCollision_exp (rate : ι → ℝ≥0) (t : ℝ≥0)
    {k : ℕ} (hk : 0 < k) {a : ℝ}
    (hs : HasSum (fun i => (rate i : ℝ) ^ k) (a ^ k)) :
    poissonCountsLaw rate t (poissonNoCollision k) =
      ENNReal.ofReal (Real.exp (-(∑' i, collisionLog k ((rate i : ℝ) * t)))) := by
  rw [poissonCounts_noCollision_product]
  have hp := (ENNReal.continuous_ofReal.tendsto _).comp
    (hasProd_collisionPhi hk (fun i => (rate i).coe_nonneg) t.coe_nonneg hs)
  have hp' : HasProd (fun i => ENNReal.ofReal (collisionPhi k ((rate i : ℝ) * t)))
      (ENNReal.ofReal (Real.exp (-(∑' i, collisionLog k ((rate i : ℝ) * t))))) := by
    simpa only [Function.comp_def, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      (collisionPhi_pos k hk (mul_nonneg (rate i).coe_nonneg t.coe_nonneg)).le)] using hp
  exact hp'.tprod_eq

theorem poissonCounts_noCollision_bounds (rate : ι → ℝ≥0) (t : ℝ≥0)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (hs : HasSum (fun i => (rate i : ℝ) ^ k) (a ^ k)) :
    ENNReal.ofReal (Real.exp (-((a * t) ^ k / (k.factorial : ℝ)))) ≤
        poissonCountsLaw rate t (poissonNoCollision k) ∧
      poissonCountsLaw rate t (poissonNoCollision k) ≤ ENNReal.ofReal (collisionPhi k (a * t)) := by
  rw [poissonCounts_noCollision_exp rate t hk hs,
    collisionPhi_eq_exp_neg_log k hk (mul_nonneg ha.le t.coe_nonneg)]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
    (tsum_collisionLog_le hk (fun i => (rate i).coe_nonneg) t.coe_nonneg hs))),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (collisionLog_le_tsum hk (fun i => (rate i).coe_nonneg) ha t.coe_nonneg hs)))⟩

end ProbabilityPowering

import ProbabilityPowering.BoundedIntegralComparison
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false

/-! # Continuous compact truncation inside the positive orthant -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Topology Classical

def positiveCutoff (m : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (((m : ℝ) + 1) * t - 1)) *
    min 1 (max 0 (2 - t / ((m : ℝ) + 1)))

theorem continuous_positiveCutoff (m : ℕ) : Continuous (positiveCutoff m) := by
  unfold positiveCutoff
  fun_prop

theorem positiveCutoff_unit (m : ℕ) (t : ℝ) :
    0 ≤ positiveCutoff m t ∧ positiveCutoff m t ≤ 1 := by
  have ha : 0 ≤ min 1 (max 0 (((m : ℝ) + 1) * t - 1)) :=
    le_min zero_le_one (le_max_left _ _)
  have hb : 0 ≤ min 1 (max 0 (2 - t / ((m : ℝ) + 1))) :=
    le_min zero_le_one (le_max_left _ _)
  refine ⟨mul_nonneg ha hb, ?_⟩
  exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) hb zero_le_one).trans_eq (one_mul 1)

theorem positiveCutoff_zero_of_lower (m : ℕ) {t : ℝ}
    (ht : t ≤ 1 / ((m : ℝ) + 1)) : positiveCutoff m t = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h : ((m : ℝ) + 1) * t - 1 ≤ 0 := by
    have := (le_div_iff₀ hm).mp ht
    nlinarith
  simp only [positiveCutoff, max_eq_left h, min_eq_right zero_le_one, zero_mul]

theorem positiveCutoff_zero_of_upper (m : ℕ) {t : ℝ}
    (ht : 2 * ((m : ℝ) + 1) ≤ t) : positiveCutoff m t = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h : 2 - t / ((m : ℝ) + 1) ≤ 0 := by
    have := (le_div_iff₀ hm).2 ht
    linarith
  simp only [positiveCutoff, max_eq_left h, min_eq_right zero_le_one, mul_zero]

theorem positiveCutoff_eventually_one {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m in atTop, positiveCutoff m t = 1 := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  filter_upwards [hm.eventually_ge_atTop (2 / t), hm.eventually_ge_atTop t] with m hlow hupp
  have h1 : 1 ≤ max 0 (((m : ℝ) + 1) * t - 1) := by
    have := (div_le_iff₀ ht).mp hlow
    exact le_trans (by linarith) (le_max_right _ _)
  have h2 : 1 ≤ max 0 (2 - t / ((m : ℝ) + 1)) := by
    have := (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 hupp
    exact le_trans (by linarith) (le_max_right _ _)
  simp only [positiveCutoff, min_eq_left h1, min_eq_left h2, mul_one]

def positiveBoxCutoff (k m : ℕ) (x : Fin k → ℝ) : ℝ := ∏ i, positiveCutoff m (x i)

theorem continuous_positiveBoxCutoff (k m : ℕ) : Continuous (positiveBoxCutoff k m) := by
  exact continuous_finset_prod _ (fun i _ => (continuous_positiveCutoff m).comp (continuous_apply i))

theorem positiveBoxCutoff_unit (k m : ℕ) (x : Fin k → ℝ) :
    0 ≤ positiveBoxCutoff k m x ∧ positiveBoxCutoff k m x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (positiveCutoff_unit m (x i)).1),
    Finset.prod_le_one (fun i _ => (positiveCutoff_unit m (x i)).1)
      (fun i _ => (positiveCutoff_unit m (x i)).2)⟩

def positiveCompactBox (k m : ℕ) : Set (Fin k → ℝ) :=
  Set.Icc (fun _ => 1 / ((m : ℝ) + 1)) (fun _ => 2 * ((m : ℝ) + 1))

theorem isCompact_positiveCompactBox (k m : ℕ) : IsCompact (positiveCompactBox k m) :=
  isCompact_Icc

theorem positiveCompactBox_positive (k m : ℕ) (x : Fin k → ℝ)
    (hx : x ∈ positiveCompactBox k m) (i : Fin k) : 0 < x i :=
  lt_of_lt_of_le (by positivity) (hx.1 i)

theorem positiveBoxCutoff_zero_off_box (k m : ℕ) (x : Fin k → ℝ)
    (hx : x ∉ positiveCompactBox k m) : positiveBoxCutoff k m x = 0 := by
  have hbad : ∃ i, x i < 1 / ((m : ℝ) + 1) ∨ 2 * ((m : ℝ) + 1) < x i := by
    by_contra h
    push_neg at h
    exact hx ⟨fun i => (h i).1, fun i => (h i).2⟩
  obtain ⟨i, hi⟩ := hbad
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with hi | hi
  · exact positiveCutoff_zero_of_lower m hi.le
  · exact positiveCutoff_zero_of_upper m hi.le

theorem positiveBoxCutoff_eventually_one (k : ℕ) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) :
    ∀ᶠ m in atTop, positiveBoxCutoff k m x = 1 := by
  have h : ∀ᶠ m in atTop, ∀ i, positiveCutoff m (x i) = 1 :=
    (Filter.eventually_all).2 (fun i => positiveCutoff_eventually_one (hx i))
  filter_upwards [h] with m hm
  simp only [positiveBoxCutoff, hm, Finset.prod_const_one]

def boundedPositiveBoxCutoff (k m : ℕ) : BoundedContinuousFunction (Fin k → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨positiveBoxCutoff k m, continuous_positiveBoxCutoff k m⟩ 1 (fun x y => by
      rw [Real.dist_eq]
      change |positiveBoxCutoff k m x - positiveBoxCutoff k m y| ≤ 1
      exact abs_le.mpr
        ⟨by linarith [(positiveBoxCutoff_unit k m x).1, (positiveBoxCutoff_unit k m y).2],
          by linarith [(positiveBoxCutoff_unit k m x).2, (positiveBoxCutoff_unit k m y).1]⟩)

theorem tendsto_integral_positiveBoxCutoff (k : ℕ) (ν : ProbabilityMeasure (Fin k → ℝ))
    (hν : ∀ᵐ x ∂(ν : Measure (Fin k → ℝ)), ∀ i, 0 < x i) :
    Tendsto (fun m => ∫ x, positiveBoxCutoff k m x ∂(ν : Measure (Fin k → ℝ)))
      atTop (𝓝 1) := by
  have h : Tendsto (fun m => ∫ x, positiveBoxCutoff k m x ∂(ν : Measure (Fin k → ℝ)))
      atTop (𝓝 (∫ _x, (1 : ℝ) ∂(ν : Measure (Fin k → ℝ)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro m
      exact (continuous_positiveBoxCutoff k m).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      exact Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (positiveBoxCutoff_unit k m x).1] using
          (positiveBoxCutoff_unit k m x).2)
    · filter_upwards [hν] with x hx
      exact tendsto_const_nhds.congr'
        ((positiveBoxCutoff_eventually_one k x hx).mono (fun _ hm => hm.symm))
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

end ProbabilityPowering

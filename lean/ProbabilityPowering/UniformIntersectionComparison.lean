import ProbabilityPowering.IntersectionKernel
import ProbabilityPowering.SubsetIntersectionIntegral
import ProbabilityPowering.BoundedIntegralComparison
import ProbabilityPowering.UniformSubsetTightness
import ProbabilityPowering.HypergeometricWindow

set_option autoImplicit false

/-! # Quantitative comparison of the actual intersection mixture and its fixed kernel -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter Set
open scoped ENNReal Topology Classical

local instance comparisonSubsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

def uniformAvoidanceKernel (n : ℕ) (ω : ℕ → Fin (n + 1)) : ℝ :=
  (hypergeometricAvoidance (n + 1) (oracleSeenExemptPair 2 (by decide) ω).1.card
    (oracleSeenExemptPair 2 (by decide) ω).2.card).toReal

theorem measurable_uniformAvoidanceKernel (n : ℕ) : Measurable (uniformAvoidanceKernel n) :=
  (measurable_of_countable (fun st : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) =>
    (hypergeometricAvoidance (n + 1) st.1.card st.2.card).toReal)).comp
      (measurable_oracleSeenExemptPair (by decide : 0 < 2))

theorem uniformAvoidanceKernel_unit (n : ℕ) (ω : ℕ → Fin (n + 1)) :
    0 ≤ uniformAvoidanceKernel n ω ∧ uniformAvoidanceKernel n ω ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (by simpa using (hypergeometricAvoidance_le_one (n + 1)
      (oracleSeenExemptPair 2 (by decide) ω).1.card (oracleSeenExemptPair 2 (by decide) ω).2.card))

def uniformDisjointProbability (n : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real
    {ω | Disjoint (oracleSeenExemptPair 2 (by decide) ω).1
      (oracleSeenExemptPair 2 (by decide) ω).2}

theorem uniformDisjointProbability_eq_integral (n : ℕ) :
    uniformDisjointProbability n =
      ∫ ω, uniformAvoidanceKernel n ω ∂iidStream (uniformSource n) := by
  simpa only [uniformDisjointProbability, uniformAvoidanceKernel, uniformSource,
    Fintype.card_fin] using
    uniform_oracleSeenExemptPair_disjoint_integral (α := Fin (n + 1)) (by decide : 0 < 2)

def uniformSizeOutsideEvent (n : ℕ) (R : ℝ) : Set (ℕ → Fin (n + 1)) :=
  {ω | R < (uniformOracleSizePair n ω).1 ∨ R < (uniformOracleSizePair n ω).2}

theorem measurableSet_uniformSizeOutsideEvent (n : ℕ) (R : ℝ) :
    MeasurableSet (uniformSizeOutsideEvent n R) :=
  (measurableSet_lt measurable_const (measurable_uniformOracleSizePair n).fst).union
    (measurableSet_lt measurable_const (measurable_uniformOracleSizePair n).snd)

theorem uniformSizeOutsideProbability_eq_oracle (n : ℕ) (R : ℝ) :
    uniformSizeOutsideProbability n R =
      (iidStream (uniformSource n)).real (uniformSizeOutsideEvent n R) := by
  change (((iidStream (uniformSource n)).map (uniformOracleSizePair n))
    ((Ioi R ×ˢ univ) ∪ (univ ×ˢ Ioi R))).toReal = _
  rw [Measure.map_apply (measurable_uniformOracleSizePair n)
    ((measurableSet_Ioi.prod MeasurableSet.univ).union (MeasurableSet.univ.prod measurableSet_Ioi))]
  congr 1
  congr 1
  ext ω
  simp [uniformSizeOutsideEvent]

theorem uniformAvoidanceKernel_error_on_window (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hlarge : 16 * R ^ 2 ≤ (n : ℝ) + 1) (ω : ℕ → Fin (n + 1))
    (hω : ω ∉ uniformSizeOutsideEvent n R) :
    |uniformAvoidanceKernel n ω - intersectionKernel (uniformOracleSizePair n ω)| ≤
      10 * R ^ 3 / Real.sqrt ((n : ℝ) + 1) := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hcoords : (uniformOracleSizePair n ω).1 ≤ R ∧ (uniformOracleSizePair n ω).2 ≤ R := by
    simpa only [uniformSizeOutsideEvent, Set.mem_setOf_eq, not_or, not_lt] using hω
  rw [uniformOracleSizePair_eq_sets] at hcoords
  have ha := (div_le_iff₀ hs).mp hcoords.1
  have hb := (div_le_iff₀ hs).mp hcoords.2
  rw [uniformAvoidanceKernel, intersectionKernel_uniformOracleSizePair]
  simpa only [Nat.cast_add, Nat.cast_one] using
    hypergeometricAvoidance_window_error (N := n + 1) (by omega) hR
      (by simpa only [Nat.cast_add, Nat.cast_one] using hlarge)
      (by simpa only [Nat.cast_add, Nat.cast_one] using ha)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hb)

/-- The complete error bound includes the tail probability on the actual oracle. -/
theorem uniformDisjointProbability_kernel_error (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hlarge : 16 * R ^ 2 ≤ (n : ℝ) + 1) :
    |uniformDisjointProbability n -
      ∫ ω, intersectionKernel (uniformOracleSizePair n ω) ∂iidStream (uniformSource n)| ≤
        10 * R ^ 3 / Real.sqrt ((n : ℝ) + 1) + 4 / R := by
  rw [uniformDisjointProbability_eq_integral]
  have h := integral_difference_le_error_add_probability
    (μ := iidStream (uniformSource n)) (measurable_uniformAvoidanceKernel n)
    (continuous_intersectionKernel.measurable.comp (measurable_uniformOracleSizePair n))
    (uniformAvoidanceKernel_unit n)
    (fun ω => ⟨intersectionKernel_nonneg _, intersectionKernel_le_one _⟩)
    (measurableSet_uniformSizeOutsideEvent n R) (by positivity)
    (uniformAvoidanceKernel_error_on_window n hR.le hlarge)
  rw [← uniformSizeOutsideProbability_eq_oracle] at h
  exact h.trans (add_le_add le_rfl (uniformSizeOutsideProbability_le n hR))

end ProbabilityPowering

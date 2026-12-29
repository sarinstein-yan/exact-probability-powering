import ProbabilityPowering.UniformSubsetJoint
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

set_option autoImplicit false

/-! # The fixed bounded kernel in the Rayleigh intersection limit -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Topology

/-- A bounded continuous extension of exp(-xy) from the nonnegative quadrant. -/
def intersectionKernel (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(max z.1 0 * max z.2 0))

theorem continuous_intersectionKernel : Continuous intersectionKernel := by
  unfold intersectionKernel
  fun_prop

theorem intersectionKernel_nonneg (z : ℝ × ℝ) : 0 ≤ intersectionKernel z :=
  (Real.exp_pos _).le

theorem intersectionKernel_le_one (z : ℝ × ℝ) : intersectionKernel z ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (le_max_right _ _))

def boundedIntersectionKernel : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨intersectionKernel, continuous_intersectionKernel⟩ 1
    (fun x y => by
      rw [Real.dist_eq]
      change |intersectionKernel x - intersectionKernel y| ≤ 1
      exact abs_le.mpr ⟨by linarith [intersectionKernel_nonneg x, intersectionKernel_le_one y],
        by linarith [intersectionKernel_le_one x, intersectionKernel_nonneg y]⟩)

theorem intersectionKernel_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intersectionKernel (x, y) = Real.exp (-(x * y)) := by
  simp only [intersectionKernel, max_eq_left hx, max_eq_left hy]

theorem uniformOracleSizePair_nonneg (n : ℕ) (ω : ℕ → Fin (n + 1)) :
    0 ≤ (uniformOracleSizePair n ω).1 ∧ 0 ≤ (uniformOracleSizePair n ω).2 := by
  rw [uniformOracleSizePair_eq_sets]
  constructor <;> exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

theorem intersectionKernel_uniformOracleSizePair (n : ℕ) (ω : ℕ → Fin (n + 1)) :
    intersectionKernel (uniformOracleSizePair n ω) =
      Real.exp (-((↑(oracleSeenExemptPair 2 (by decide) ω).1.card : ℝ) *
        (oracleSeenExemptPair 2 (by decide) ω).2.card / ((n : ℝ) + 1))) := by
  rw [uniformOracleSizePair_eq_sets]
  rw [intersectionKernel_of_nonneg (by positivity) (by positivity)]
  congr 2
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by positivity)]

def rayleighIntersectionIntegral : ℝ :=
  ∫ z, intersectionKernel z ∂(rayleighPairLaw : Measure (ℝ × ℝ))

/-- Weak convergence applies to this single fixed bounded continuous kernel. -/
theorem tendsto_uniformSizePair_kernel_integral :
    Tendsto (fun n => ∫ z, intersectionKernel z ∂(uniformSizePairLaw n : Measure (ℝ × ℝ)))
      atTop (𝓝 rayleighIntersectionIntegral) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_uniformSizePairLaw boundedIntersectionKernel

theorem uniformSizePair_kernel_integral_eq_oracle (n : ℕ) :
    (∫ z, intersectionKernel z ∂(uniformSizePairLaw n : Measure (ℝ × ℝ))) =
      ∫ ω, intersectionKernel (uniformOracleSizePair n ω) ∂iidStream (uniformSource n) := by
  change (∫ z, intersectionKernel z ∂((iidStream (uniformSource n)).map
    (uniformOracleSizePair n))) = _
  exact integral_map (measurable_uniformOracleSizePair n).aemeasurable
    continuous_intersectionKernel.measurable.aestronglyMeasurable

theorem tendsto_uniformOracle_kernel_integral :
    Tendsto (fun n => ∫ ω, intersectionKernel (uniformOracleSizePair n ω)
      ∂iidStream (uniformSource n)) atTop (𝓝 rayleighIntersectionIntegral) := by
  simpa only [uniformSizePair_kernel_integral_eq_oracle] using
    tendsto_uniformSizePair_kernel_integral

end ProbabilityPowering

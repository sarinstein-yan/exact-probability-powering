import ProbabilityPowering.UniformIntersectionComparison

set_option autoImplicit false

/-! # Convergence of the actual empty-intersection probability to the Rayleigh integral -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped Topology

/-- First choose a large size window, then let the source size tend to infinity. -/
theorem tendsto_uniformDisjointProbability_kernel_error :
    Tendsto (fun n => uniformDisjointProbability n -
      ∫ ω, intersectionKernel (uniformOracleSizePair n ω) ∂iidStream (uniformSource n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R : ℝ := 16 / ε
  have hR : 0 < R := div_pos (by norm_num) hε
  have htail : 4 / R = ε / 4 := by dsimp [R]; field_simp; ring
  have hsmall := (tendsto_uniformSquare_argument (10 * R ^ 3)).eventually
    (gt_mem_nhds (show 0 < ε / 2 by positivity))
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  filter_upwards [hsmall, hn.eventually (eventually_ge_atTop (16 * R ^ 2))] with n hne hlarge
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt (uniformDisjointProbability_kernel_error n hR hlarge)
  rw [htail]
  linarith

/-- This is the event for consecutive blocks decoded from the original IID oracle.
The limiting integral is not assigned its numerical value by definition. -/
theorem tendsto_uniformDisjointProbability_integral :
    Tendsto uniformDisjointProbability atTop (𝓝 rayleighIntersectionIntegral) := by
  have h := tendsto_uniformDisjointProbability_kernel_error.add
    tendsto_uniformOracle_kernel_integral
  simpa only [sub_add_cancel, zero_add] using h

end ProbabilityPowering
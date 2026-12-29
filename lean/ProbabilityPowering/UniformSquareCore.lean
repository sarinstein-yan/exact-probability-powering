import ProbabilityPowering.UniformMapFirst
import ProbabilityPowering.UniformMapTailLimit
import ProbabilityPowering.UniformCost

set_option autoImplicit false

/-! # The two-point map law and the uniform square sampling-cost coefficient -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

/-- Expectation of the actual decoded oracle's stopping count, retaining infinity before integration. -/
def uniformMeanMapCount (n : ℕ) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (uniformMapCount n ω) ∂iidStream (uniformSource n)).toReal

theorem uniformMeanMapCount_eq_blockMean (n : ℕ) :
    uniformMeanMapCount n = (meanMapCount (uniformSource n) 2 (by decide)).toReal := by
  rw [meanMapCount_eq_decodedTime]
  rfl

theorem uniformMeanMapCount_eq_integral (n : ℕ) :
    uniformMeanMapCount n =
      ∫ ω, (ENat.toENNReal (uniformMapCount n ω)).toReal ∂iidStream (uniformSource n) := by
  symm
  apply integral_toReal
  · exact ((measurable_stoppingTimeENNReal cftpTime_isStoppingTime).comp
      (measurable_decodedBlocks (by decide : 0 < 2))).aemeasurable
  · apply ae_lt_top ((measurable_stoppingTimeENNReal cftpTime_isStoppingTime).comp
      (measurable_decodedBlocks (by decide : 0 < 2)))
    change (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks 2 (by decide) ω))
      ∂iidStream (uniformSource n)) ≠ ⊤
    rw [← meanMapCount_eq_decodedTime]
    exact meanMapCount_ne_top (uniformSource n) (by decide)

theorem uniformMeanMapCount_split (n : ℕ) :
    uniformMeanMapCount n = 3 - uniformMapCDF n 1 - uniformMapCDF n 2 +
      uniformMapTailRemainder n := by
  have hs : Summable (fun m : ℕ => (uniformMapTail n m).toReal) := by
    apply ENNReal.summable_toReal
    rw [uniformMapTail_tsum]
    exact meanMapCount_ne_top (uniformSource n) (by decide)
  have he := hs.sum_add_tsum_nat_add 3
  have hm : uniformMeanMapCount n = ∑' m : ℕ, (uniformMapTail n m).toReal := by
    rw [uniformMeanMapCount_eq_blockMean, ← uniformMapTail_tsum,
      ENNReal.tsum_toReal_eq (uniformMapTail_ne_top n)]
  have hr : uniformMapTailRemainder n = ∑' m : ℕ, (uniformMapTail n (m + 3)).toReal := by
    rw [uniformMapTailRemainder, ENNReal.tsum_toReal_eq (fun _ => uniformMapTail_ne_top _ _)]
    apply tsum_congr
    intro m
    rw [Nat.add_comm]
  rw [hm, ← he, ← hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    uniformMapTail_zero, ENNReal.toReal_one]
  rw [uniformMapCDF_eq_one_sub_tail, uniformMapCDF_eq_one_sub_tail]
  ring

theorem tendsto_uniformMapMass_two :
    Tendsto (fun n => uniformMapMass n 2) atTop (𝓝 (1 / 3 : ℝ)) := by
  have h := tendsto_uniformMapCDF_two.sub tendsto_uniformMapCDF_one
  simpa only [show (2 : ℕ) = 1 + 1 from rfl, uniformMapMass_succ, sub_zero] using h

theorem tendsto_uniformMapMass_three :
    Tendsto (fun n => uniformMapMass n 3) atTop (𝓝 (2 / 3 : ℝ)) := by
  have h := tendsto_uniformMapCDF_three.sub tendsto_uniformMapCDF_two
  convert h using 1
  · funext n
    exact uniformMapMass_succ n 2
  · norm_num

theorem tendsto_uniformMeanMapCount :
    Tendsto uniformMeanMapCount atTop (𝓝 (8 / 3 : ℝ)) := by
  have h := (((tendsto_const_nhds (x := (3 : ℝ))).sub tendsto_uniformMapCDF_one).sub
    tendsto_uniformMapCDF_two).add tendsto_uniformMapTailRemainder
  convert h using 1
  · funext n
    exact uniformMeanMapCount_split n
  · norm_num

theorem uniformMeanOracleCost_wald (n : ℕ) :
    meanOracleCost (uniformSource n) 2 =
      meanCollisionTime (uniformSource n) 2 * uniformMeanMapCount n := by
  rw [meanOracleCost_wald (uniformSource n) (by decide)]
  rfl

theorem tendsto_uniformMeanOracleCost_ratio :
    Tendsto (fun n => meanOracleCost (uniformSource n) 2 / Real.sqrt ((n : ℝ) + 1))
      atTop (𝓝 ((8 / 3 : ℝ) * Real.sqrt (Real.pi / 2))) := by
  have h := tendsto_uniformMeanMapCount.mul tendsto_uniformSquare_mean_ratio
  convert h using 1
  funext n
  rw [uniformMeanOracleCost_wald]
  ring

/-- Proposition uniform-square for the original sampler on N=n+1 labels. -/
theorem uniform_square_core_limits :
    Tendsto (fun n => uniformMapMass n 2) atTop (𝓝 (1 / 3 : ℝ)) ∧
    Tendsto (fun n => uniformMapMass n 3) atTop (𝓝 (2 / 3 : ℝ)) ∧
    Tendsto uniformMeanMapCount atTop (𝓝 (8 / 3 : ℝ)) ∧
    Tendsto (fun n => meanOracleCost (uniformSource n) 2 / Real.sqrt ((n : ℝ) + 1))
      atTop (𝓝 ((8 / 3 : ℝ) * Real.sqrt (Real.pi / 2))) :=
  ⟨tendsto_uniformMapMass_two, tendsto_uniformMapMass_three,
    tendsto_uniformMeanMapCount, tendsto_uniformMeanOracleCost_ratio⟩

end ProbabilityPowering

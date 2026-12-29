import ProbabilityPowering.UniformPowerMapBasics
import ProbabilityPowering.UniformMapCountBasics

set_option autoImplicit false

/-! # Identification of the general-power constant with the square-case value

Both existing limits refer to the same original-oracle CDF. Uniqueness of
that limit identifies the constant, retaining the previously proved explicit
Rayleigh integral evaluation rather than introducing a second definition.
-/

noncomputable section
namespace ProbabilityPowering
open Filter
open scoped Topology

theorem uniformPowerMapCDF_two_eq_square (n m : ℕ) :
    uniformPowerMapCDF n 2 (by decide) m = uniformMapCDF n m := rfl

theorem uniformPowerCoalescenceConstant_two : uniformPowerCoalescenceConstant 2 = 1 / 3 := by
  have h := tendsto_uniformPowerMapCDF_critical 2 (by decide)
  simp only [uniformPowerMapCDF_two_eq_square] at h
  exact tendsto_nhds_unique h tendsto_uniformMapCDF_two

theorem uniformPowerCoalescenceConstant_two_eq_rayleigh :
    uniformPowerCoalescenceConstant 2 = rayleighIntersectionIntegral := by
  rw [uniformPowerCoalescenceConstant_two, rayleighIntersectionIntegral_eq_one_third]

end ProbabilityPowering

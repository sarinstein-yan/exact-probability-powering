import ProbabilityPowering.UniformRemainingMean
import ProbabilityPowering.RemainingCFTP

set_option autoImplicit false

/-! # Finite-uniform CFTP means from the exact remaining-map recursion -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

theorem uniform_meanMapCount_eq_remaining (hk : 0 < k) (hn : 2 ≤ Fintype.card α) :
    meanMapCount (PMF.uniformOfFintype α) k hk = uniformRemainingMean α k hk (Fintype.card α) := by
  rw [meanMapCount_eq_remaining_of_card _ hk Finset.univ (by simp) (by simpa using hn),
    uniform_remainingMapMean_card, Finset.card_univ]

/-- This identity includes the one-label case and always charges the first map. -/
theorem uniform_meanMapCount_forced_first (hk : 0 < k) :
    meanMapCount (PMF.uniformOfFintype α) k hk = 1 +
      ∑ d ∈ Finset.Icc 1 (Fintype.card α),
        uniformBlockDistinctLaw α k hk d * uniformRemainingMean α k hk d := by
  rw [meanMapCount_forced_first]
  congr 1
  simp_rw [uniform_remainingMapMean_card hk]
  rw [pmf_tsum_map_observable (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
    (fun B => B.word.toFinset.card) (uniformRemainingMean α k hk)]
  change (∑' d, uniformBlockDistinctLaw α k hk d * uniformRemainingMean α k hk d) = _
  apply tsum_eq_sum
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    rw [uniformBlockDistinctLaw_zero, zero_mul]
  · have hgt : Fintype.card α < d := by
      simp only [Finset.mem_Icc, not_and] at hd
      exact Nat.lt_of_not_ge (hd (by omega))
    rw [uniformBlockDistinctLaw_eq_zero_of_gt hk d hgt, zero_mul]

theorem uniform_meanMapCount_forced_first_real (hk : 0 < k) :
    (meanMapCount (PMF.uniformOfFintype α) k hk).toReal = 1 +
      ∑ d ∈ Finset.Icc 1 (Fintype.card α),
        (uniformBlockDistinctLaw α k hk d).toReal * uniformRemainingMaps α k hk d := by
  have hfin (d : ℕ) : uniformBlockDistinctLaw α k hk d * uniformRemainingMean α k hk d ≠ ⊤ :=
    ENNReal.mul_ne_top ((uniformBlockDistinctLaw α k hk).apply_ne_top d)
      (uniformRemainingMean_ne_top hk d)
  rw [uniform_meanMapCount_forced_first,
    ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr (fun d _ => hfin d)),
    ENNReal.toReal_one, ENNReal.toReal_sum (fun d _ => hfin d)]
  simp only [ENNReal.toReal_mul, uniformRemainingMaps]

theorem uniform_meanMapCount_eq_remaining_real (hk : 0 < k) (hn : 2 ≤ Fintype.card α) :
    (meanMapCount (PMF.uniformOfFintype α) k hk).toReal =
      uniformRemainingMaps α k hk (Fintype.card α) := by
  rw [uniform_meanMapCount_eq_remaining hk hn]
  rfl

theorem uniform_meanMapCount_card_one (hk : 0 < k) (hn : Fintype.card α = 1) :
    meanMapCount (PMF.uniformOfFintype α) k hk = 1 := by
  rw [uniform_meanMapCount_forced_first, hn]
  simp only [Finset.Icc_self, Finset.sum_singleton, uniformRemainingMean_one, mul_zero, add_zero]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem uniform_oracle_map_mean (hk : 0 < k) (hn : 2 ≤ Fintype.card α) :
    (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω)) ∂iidStream (PMF.uniformOfFintype α)) =
      uniformRemainingMean α k hk (Fintype.card α) := by
  rw [← meanMapCount_eq_decodedTime, uniform_meanMapCount_eq_remaining hk hn]

theorem uniform_oracle_cost_remaining (hk : 0 < k) (hn : 2 ≤ Fintype.card α) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream (PMF.uniformOfFintype α)) =
      meanBlockLength (PMF.uniformOfFintype α) k hk * uniformRemainingMean α k hk (Fintype.card α) := by
  rw [oracleCost_wald, uniform_meanMapCount_eq_remaining hk hn]

theorem uniform_oracle_cost_forced_first (hk : 0 < k) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream (PMF.uniformOfFintype α)) =
      meanBlockLength (PMF.uniformOfFintype α) k hk * (1 +
        ∑ d ∈ Finset.Icc 1 (Fintype.card α),
          uniformBlockDistinctLaw α k hk d * uniformRemainingMean α k hk d) := by
  rw [oracleCost_wald, uniform_meanMapCount_forced_first]

end ProbabilityPowering

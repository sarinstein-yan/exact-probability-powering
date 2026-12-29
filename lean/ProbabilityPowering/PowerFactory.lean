import ProbabilityPowering.DictionaryExpectation

set_option autoImplicit false

/-!
# The general power-factory guarantees

All random quantities are defined from the original sample stream independently
of its law. The constant below is the general k-dependent constant; the sharper
square constant is a separate manuscript claim.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α] {k : ℕ}

theorem powerFactory_general (p : PMF α) (hk : 2 ≤ k) :
    0 < coalescenceConstant k ∧
    (∀ᵐ ω ∂iidStream p, oracleCallTime k ω ≠ ⊤) ∧
    (∀ y, iidStream p {ω | oracleOutput k (by omega) ω = y} = p y ^ k / powerSum p k) ∧
    meanOracleCost p k = meanCollisionTime p k *
      (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k (by omega) ω)) ∂iidStream p).toReal ∧
    meanOracleCost p k ≤ coalescenceConstant k * meanCollisionTime p k ∧
    coalescenceConstant k * meanCollisionTime p k ≤
      (k : ℝ) * coalescenceConstant k / collisionScale p k ∧
    (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) /
      collisionScale p k ≤ meanCollisionTime p k ∧
    (∫⁻ ω, oracleDictionaryOps k (by omega) ω ∂iidStream p) ≤
      ENNReal.ofReal (13 * (k : ℝ) * coalescenceConstant k / collisionScale p k) ∧
    (∫⁻ ω, oraclePeakDictionaryEntries k (by omega) ω ∂iidStream p) ≤
      ENNReal.ofReal (3 * (k : ℝ) * coalescenceConstant k / collisionScale p k) ∧
    (∫⁻ ω, oraclePeakStoredLabels k (by omega) ω ∂iidStream p) ≤
      ENNReal.ofReal (12 * (k : ℝ) * coalescenceConstant k / collisionScale p k) := by
  exact ⟨coalescenceConstant_pos (by omega),
    iidStream_ae_oracleCallTime_finite p (by omega),
    oracleOutput_probability p (by omega),
    meanOracleCost_wald p (by omega),
    (meanOracleCost_collision_order_bounds p hk).1,
    (meanOracleCost_collision_order_bounds p hk).2,
    (meanCollisionTime_bounds p (by omega)).1,
    oracleDictionaryOps_collision_order_bound p hk,
    oraclePeakDictionaryEntries_collision_order_bound p hk,
    oraclePeakStoredLabels_collision_order_bound p hk⟩

/-- The same finite constant works for every source law and support. -/
theorem powerFactory_uniform_constant (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : PMF α,
      meanOracleCost p k ≤ C * meanCollisionTime p k ∧
      C * meanCollisionTime p k ≤ (k : ℝ) * C / collisionScale p k ∧
      (∫⁻ ω, oracleDictionaryOps k (by omega) ω ∂iidStream p) ≤
        ENNReal.ofReal (13 * (k : ℝ) * C / collisionScale p k) ∧
      (∫⁻ ω, oraclePeakStoredLabels k (by omega) ω ∂iidStream p) ≤
        ENNReal.ofReal (12 * (k : ℝ) * C / collisionScale p k) := by
  refine ⟨coalescenceConstant k, coalescenceConstant_pos (by omega), fun p => ?_⟩
  exact ⟨(meanOracleCost_collision_order_bounds p hk).1,
    (meanOracleCost_collision_order_bounds p hk).2,
    oracleDictionaryOps_collision_order_bound p hk,
    oraclePeakStoredLabels_collision_order_bound p hk⟩

end ProbabilityPowering

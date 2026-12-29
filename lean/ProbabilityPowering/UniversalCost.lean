import ProbabilityPowering.UniversalExactness
import ProbabilityPowering.SquareCost

set_option autoImplicit false

/-! # Instancewise and collision-scale optimality among universal exact algorithms -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

def powerOrderLowerConstant (k : ℕ) : ℝ :=
  (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ))

def powerOrderUpperConstant (k : ℕ) : ℝ := (k : ℝ) * coalescenceConstant k

theorem powerOrderLowerConstant_pos (k : ℕ) : 0 < powerOrderLowerConstant k := by
  unfold powerOrderLowerConstant
  positivity

theorem powerOrderUpperConstant_pos {k : ℕ} (hk : 0 < k) : 0 < powerOrderUpperConstant k :=
  mul_pos (by exact_mod_cast hk) (coalescenceConstant_pos hk)

variable {Seed α : Type*} [MeasurableSpace Seed] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Countable α] [DecidableEq α]

namespace CausalOracleAlgorithm

variable (A : CausalOracleAlgorithm Seed α) (ν : Measure Seed) [IsProbabilityMeasure ν]

def meanCalls (p : PMF α) : ℝ≥0∞ :=
  ∫⁻ z, ENat.toENNReal (A.callTime z) ∂randomizedOracleLaw ν p

omit [MeasurableSingletonClass α] [Countable α] [DecidableEq α] in
theorem measurable_cost :
    Measurable (fun z : Seed × (ℕ → α) => ENat.toENNReal (A.callTime z)) := by
  have hm : @Measurable ℕ∞ ℝ≥0∞ ENat.instMeasurableSpace _ ENat.toENNReal :=
    measurable_of_countable ENat.toENNReal
  exact hm.comp A.measurable_callTime

theorem randomized_collisionTime_mean (p : PMF α) (k : ℕ) :
    (∫⁻ z : Seed × (ℕ → α), ENat.toENNReal (collisionTime k z.2)
      ∂randomizedOracleLaw ν p) =
        ∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p := by
  have hm := measurable_stoppingTimeENNReal (collisionTime_isStoppingTime (α := α) k)
  have hp : Measurable (fun z : Seed × (ℕ → α) => ENat.toENNReal (collisionTime k z.2)) :=
    hm.comp measurable_snd
  rw [randomizedOracleLaw, lintegral_prod _ hp.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

variable [Nontrivial α]

theorem universallyExact_meanCalls_ge_collision {k : ℕ} (hk : 0 < k)
    (hU : A.UniversallyExact ν k hk) (p : PMF α) :
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≤ A.meanCalls ν p := by
  rw [← randomized_collisionTime_mean ν p k]
  apply lintegral_mono_ae
  filter_upwards [A.universallyExact_callTime_ae_ge_collision ν hk hU p] with z hz
  exact ENat.toENNReal_mono hz

theorem universallyExact_instancewise_comparison {k : ℕ} (hk : 2 ≤ k)
    (hU : A.UniversallyExact ν k (by omega)) (p : PMF α) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≤
      ENNReal.ofReal (coalescenceConstant k) * A.meanCalls ν p :=
  (oracleCost_le_collision_mean p hk).trans
    (mul_le_mul' le_rfl (A.universallyExact_meanCalls_ge_collision ν (by omega) hU p))

theorem universallyExact_square_comparison
    (hU : A.UniversallyExact ν 2 (by decide)) (p : PMF α) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime 2 ω) ∂iidStream p) ≤
      ENNReal.ofReal ((691 : ℝ) / 64) * A.meanCalls ν p :=
  (square_oracleCost_le_collision_mean p).trans
    (mul_le_mul' le_rfl (A.universallyExact_meanCalls_ge_collision ν (by decide) hU p))

theorem universallyExact_collision_scale_lower {k : ℕ} (hk : 0 < k)
    (hU : A.UniversallyExact ν k hk) (p : PMF α) :
    ENNReal.ofReal (powerOrderLowerConstant k / collisionScale p k) ≤ A.meanCalls ν p :=
  (collisionTime_mean_bounds p hk).1.trans
    (A.universallyExact_meanCalls_ge_collision ν hk hU p)

/-- Explicit positive constants depending only on k establish the optimal
collision-scale order. The competitor may have infinite expected cost. -/
theorem universallyExact_optimal_collision_order {k : ℕ} (hk : 2 ≤ k)
    (hU : A.UniversallyExact ν k (by omega)) :
    0 < powerOrderLowerConstant k ∧ 0 < powerOrderUpperConstant k ∧
      ∀ p : PMF α,
        ENNReal.ofReal (powerOrderLowerConstant k / collisionScale p k) ≤ A.meanCalls ν p ∧
        (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≤
          ENNReal.ofReal (powerOrderUpperConstant k / collisionScale p k) :=
  ⟨powerOrderLowerConstant_pos k, powerOrderUpperConstant_pos (by omega), fun p =>
    ⟨A.universallyExact_collision_scale_lower ν (by omega) hU p,
      oracleCost_collision_order_bound p hk⟩⟩

end CausalOracleAlgorithm

end ProbabilityPowering

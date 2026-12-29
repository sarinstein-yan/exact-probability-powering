import ProbabilityPowering.GroupUniformCost
import ProbabilityPowering.OracleExecution
import ProbabilityPowering.BlockCost
import Mathlib.Tactic.Finiteness

set_option autoImplicit false

/-!
# Additional mathematical claims in the main-text introduction

Odds under powering, the failure of aggregation to commute with powering,
uniform collision order with constants depending only on the power, and an
actual original-oracle counterexample to returning the first repeated label.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem powered_odds {α : Type*} (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a b : α) (hb : 0 < mass p b) :
    mass (powered p k hk) a / mass (powered p k hk) b =
      (mass p a / mass p b) ^ k := by
  rw [powered_mass, powered_mass, div_pow]
  have hS := (realPowerSum_pos p hk).ne'
  have hbk := (pow_pos hb k).ne'
  field_simp

def threeToTwo (x : Fin 3) : Bool := x = 0

theorem powered_double_odds {α : Type*} (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a b : α) (hb : 0 < mass p b) (hab : mass p a = 2 * mass p b) :
    mass (powered p k hk) a / mass (powered p k hk) b = (2 : ℝ) ^ k := by
  have hr : mass p a / mass p b = 2 := by
    rw [hab]
    field_simp
  rw [powered_odds p k hk a b hb, hr]

theorem powering_aggregation_counterexample :
    mass ((powered (uniformSource 2) 2 (by decide)).map threeToTwo) true = (1 / 3 : ℝ) ∧
      mass (powered ((uniformSource 2).map threeToTwo) 2 (by decide)) true = (1 / 5 : ℝ) := by
  norm_num [mass, PMF.map_apply, powered_apply, powerSum, tsum_fintype, Fin.sum_univ_succ,
    uniformSource, PMF.uniformOfFintype_apply, threeToTwo]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

theorem powering_aggregation_not_commute :
    (powered (uniformSource 2) 2 (by decide)).map threeToTwo ≠
      powered ((uniformSource 2).map threeToTwo) 2 (by decide) := by
  intro h
  have he := congrArg (fun r : PMF Bool => mass r true) h
  dsimp only at he
  rw [powering_aggregation_counterexample.1, powering_aggregation_counterexample.2] at he
  norm_num at he

theorem uniformSource_collision_scale (n k : ℕ) (hk : 0 < k) :
    collisionScale (uniformSource n) k =
      (((n : ℝ) + 1) ^ (1 - 1 / (k : ℝ)))⁻¹ := by
  rw [collisionScale, uniformSource_power_sum n k hk,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp

theorem uniform_meanCollisionTime_order_bounds (n k : ℕ) (hk : 0 < k) :
    (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) *
      ((n : ℝ) + 1) ^ (1 - 1 / (k : ℝ)) ≤ meanCollisionTime (uniformSource n) k ∧
    meanCollisionTime (uniformSource n) k ≤
      (k : ℝ) * ((n : ℝ) + 1) ^ (1 - 1 / (k : ℝ)) := by
  simpa only [uniformSource_collision_scale n k hk, div_inv_eq_mul] using
    meanCollisionTime_bounds (uniformSource n) hk

def biasedBinarySource : PMF Bool := PMF.bernoulli (1 / 3)
  (by exact_mod_cast (show (1 : ℝ) / 3 ≤ 1 by norm_num))

theorem uniform_meanCollisionTime_order (k : ℕ) (hk : 0 < k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c * ((n : ℝ) + 1) ^ (1 - 1 / (k : ℝ)) ≤ meanCollisionTime (uniformSource n) k ∧
      meanCollisionTime (uniformSource n) k ≤
        C * ((n : ℝ) + 1) ^ (1 - 1 / (k : ℝ)) := by
  refine ⟨(k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)),
    (k : ℝ), ?_, by positivity, fun n => uniform_meanCollisionTime_order_bounds n k hk⟩
  apply mul_pos (Real.rpow_pos_of_pos (by positivity) _)
  apply Real.Gamma_pos_of_pos
  positivity

def biasBlockAA : CollisionBlock Bool 2 :=
  ⟨[true], true, by decide, by decide⟩

def biasBlockABA : CollisionBlock Bool 2 :=
  ⟨[true, false], true, by decide, by decide⟩

def biasBlockBAA : CollisionBlock Bool 2 :=
  ⟨[false, true], true, by decide, by decide⟩

theorem biased_firstWinner_lower :
    (7 / 27 : ℝ) ≤
      mass ((collisionBlockLaw biasedBinarySource 2 (by decide)).map CollisionBlock.winner) true := by
  classical
  have h := ENNReal.sum_le_tsum (f := fun B : CollisionBlock Bool 2 =>
    if true = B.winner then collisionBlockLaw biasedBinarySource 2 (by decide) B else 0)
    {biasBlockAA, biasBlockABA, biasBlockBAA}
  have h₁ : biasBlockAA ≠ biasBlockABA := by
    intro h
    have := congrArg CollisionBlock.history h
    simp [biasBlockAA, biasBlockABA] at this
  have h₂ : biasBlockAA ≠ biasBlockBAA := by
    intro h
    have := congrArg CollisionBlock.history h
    simp [biasBlockAA, biasBlockBAA] at this
  have h₃ : biasBlockABA ≠ biasBlockBAA := by
    intro h
    have := congrArg CollisionBlock.history h
    simp [biasBlockABA, biasBlockBAA] at this
  have hb : (∑ B ∈ ({biasBlockAA, biasBlockABA, biasBlockBAA} : Finset (CollisionBlock Bool 2)),
      if true = B.winner then collisionBlockLaw biasedBinarySource 2 (by decide) B else 0) ≤
      ((collisionBlockLaw biasedBinarySource 2 (by decide)).map CollisionBlock.winner) true := by
    rw [PMF.map_apply]
    convert h using 1
    congr 1
    funext B
    split_ifs <;> rfl
  have hr := ENNReal.toReal_mono
    (((collisionBlockLaw biasedBinarySource 2 (by decide)).map CollisionBlock.winner).apply_ne_top true) hb
  have he : (∑ B ∈ ({biasBlockAA, biasBlockABA, biasBlockBAA} : Finset (CollisionBlock Bool 2)),
      if true = B.winner then collisionBlockLaw biasedBinarySource 2 (by decide) B else 0).toReal =
      (7 / 27 : ℝ) := by
    norm_num [Finset.sum_insert, h₁, h₂, h₃, collisionBlockLaw_apply, blockMass,
      CollisionBlock.word, wordWeight, biasBlockAA, biasBlockABA, biasBlockBAA,
      biasedBinarySource, PMF.bernoulli_apply]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
      NNReal.coe_sub (show (1 / 3 : ℝ≥0) ≤ 1 by
        exact_mod_cast (show (1 : ℝ) / 3 ≤ 1 by norm_num))]
    norm_num
  rw [he] at hr
  exact hr

theorem biased_powered_mass :
    mass (powered biasedBinarySource 2 (by decide)) true = (1 / 5 : ℝ) := by
  norm_num [mass, powered_apply, powerSum, tsum_fintype, biasedBinarySource, PMF.bernoulli_apply]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_pow,
    NNReal.coe_sub (show (1 / 3 : ℝ≥0) ≤ 1 by
      exact_mod_cast (show (1 : ℝ) / 3 ≤ 1 by norm_num))]
  norm_num

theorem firstCollisionWinner_not_powered :
    (collisionBlockLaw biasedBinarySource 2 (by decide)).map CollisionBlock.winner ≠
      powered biasedBinarySource 2 (by decide) := by
  intro he
  have h := biased_firstWinner_lower
  rw [he, biased_powered_mass] at h
  norm_num at h

theorem firstCollisionWinner_law {α : Type*} [DecidableEq α] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (iidStream p).map (fun ω => (readCollisionBlock k hk ω).winner) =
      ((collisionBlockLaw p k hk).map CollisionBlock.winner).toMeasure := by
  rw [← PMF.toMeasure_map CollisionBlock.winner _ (measurable_of_countable _),
    ← readCollisionBlock_law p hk,
    Measure.map_map (measurable_of_countable _) (measurable_readCollisionBlock hk)]
  rfl

theorem firstCollisionWinner_probability {α : Type*} [DecidableEq α] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a : α) :
    iidStream p {ω | (readCollisionBlock k hk ω).winner = a} =
      ((collisionBlockLaw p k hk).map CollisionBlock.winner) a := by
  have hm : Measurable (fun ω : ℕ → α => (readCollisionBlock k hk ω).winner) :=
    (measurable_of_countable CollisionBlock.winner).comp (measurable_readCollisionBlock hk)
  change iidStream p ((fun ω => (readCollisionBlock k hk ω).winner) ⁻¹' {a}) = _
  rw [← Measure.map_apply hm (measurableSet_singleton a), firstCollisionWinner_law,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

theorem raw_firstCollisionWinner_counterexample :
    (iidStream biasedBinarySource {ω | (readCollisionBlock 2 (by decide) ω).winner = true}).toReal >
      mass (powered biasedBinarySource 2 (by decide)) true := by
  rw [firstCollisionWinner_probability, biased_powered_mass]
  have h := biased_firstWinner_lower
  change (1 / 5 : ℝ) < mass ((collisionBlockLaw biasedBinarySource 2 (by decide)).map
    CollisionBlock.winner) true
  linarith

end ProbabilityPowering

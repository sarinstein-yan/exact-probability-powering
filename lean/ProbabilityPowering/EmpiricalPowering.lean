import ProbabilityPowering.MainTextCorollaries

set_option autoImplicit false

/-! # Empirical versus population powering, and two elementary identities

The empirical counterexample uses TWO independent observations, then samples
exactly from the square of their empirical frequency distribution.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

theorem powered_uniformSource (n k : ℕ) (hk : 0 < k) :
    powered (uniformSource n) k hk = uniformSource n := by
  apply PMF.ext
  intro x
  apply (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change mass (powered (uniformSource n) k hk) x = mass (uniformSource n) x
  rw [powered_mass, uniformSource_power_sum n k hk, uniformSource_mass]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [Nat.succ_sub_one, div_inv_eq_mul, inv_pow, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

section Rejection
variable {α : Type*} [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

theorem groupOracleCost_renewal (p : PMF α) {k : ℕ} (hk : 2 ≤ k) :
    meanGroupOracleCost p k (by omega) =
      2 + (∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2)) +
        (1 - realPowerSum p k) * meanGroupOracleCost p k (by omega) := by
  rw [meanGroupOracleCost_formula p hk]
  have hS : realPowerSum p k ≠ 0 := (realPowerSum_pos p (by omega)).ne'
  field_simp
  ring

end Rejection

/-- Exact frequency distribution of the observed pair, including repeated labels. -/
def empiricalPairLaw (x y : Bool) : PMF Bool :=
  (uniformSource 1).map (fun i => if i = 0 then x else y)

/-- Draw an IID pair from p, then use its exact powered empirical law. -/
def empiricalPairSquaredOutput (p : PMF Bool) : PMF Bool :=
  p.bind (fun x => p.bind (fun y => powered (empiricalPairLaw x y) 2 (by decide)))

theorem empiricalPair_squared_counterexample :
    mass (empiricalPairSquaredOutput biasedBinarySource) true = (1 / 3 : ℝ) ∧
      mass (powered biasedBinarySource 2 (by decide)) true = (1 / 5 : ℝ) := by
  refine ⟨?_, biased_powered_mass⟩
  norm_num [mass, empiricalPairSquaredOutput, PMF.bind_apply, empiricalPairLaw,
    powered_apply, powerSum, PMF.map_apply, tsum_fintype, Fin.sum_univ_succ,
    uniformSource, PMF.uniformOfFintype_apply, biasedBinarySource, PMF.bernoulli_apply]
  have h2 : ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) ^ 2 ≠ 0 := by simp
  have h22 : (2 : ℝ≥0∞)⁻¹ ^ 2 + 2⁻¹ ^ 2 ≠ 0 := by simp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num [ENNReal.toReal_sub_of_le]

theorem empiricalPair_squared_not_population :
    empiricalPairSquaredOutput biasedBinarySource ≠
      powered biasedBinarySource 2 (by decide) := by
  intro h
  have he := congrArg (fun p : PMF Bool => mass p true) h
  dsimp only at he
  rw [empiricalPair_squared_counterexample.1,
    empiricalPair_squared_counterexample.2] at he
  norm_num at he

end ProbabilityPowering

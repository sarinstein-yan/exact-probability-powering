import ProbabilityPowering.EmpiricalPowering
import ProbabilityPowering.MainTextClosure

set_option autoImplicit false

/-! # Finite voting and local temperature are different sampling interfaces

The introduction makes two distinct non-equivalence claims.  These concrete
finite examples use full-support input laws and actual PMF pushforwards.
They are not claims that every voting rule or every input must disagree.

For three IID Bernoulli(1/3) observations, majority voting has mass 7/27,
whereas population squaring has mass 1/5.  For a two-step binary process,
squaring each conditional distribution (temperature 1/2) preserves a fair
first-step marginal, whereas globally squaring the path law does not.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

def majorityThree (x y z : Bool) : Bool :=
  (x && y) || (x && z) || (y && z)

def majorityThreeOutput (p : PMF Bool) : PMF Bool :=
  p.bind (fun x => p.bind (fun y => p.map (majorityThree x y)))

theorem majorityThree_squared_counterexample :
    mass (majorityThreeOutput biasedBinarySource) true = (7 / 27 : ℝ) ∧
      mass (powered biasedBinarySource 2 (by decide)) true = (1 / 5 : ℝ) := by
  refine ⟨?_, biased_powered_mass⟩
  norm_num [mass, majorityThreeOutput, PMF.bind_apply, PMF.map_apply,
    tsum_fintype, majorityThree, biasedBinarySource, PMF.bernoulli_apply]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
    NNReal.coe_sub (show (1 / 3 : ℝ≥0) ≤ 1 by norm_num)]
  norm_num

theorem majorityThree_not_powered :
    majorityThreeOutput biasedBinarySource ≠
      powered biasedBinarySource 2 (by decide) := by
  intro h
  have he := congrArg (fun p : PMF Bool => mass p true) h
  change mass (majorityThreeOutput biasedBinarySource) true =
    mass (powered biasedBinarySource 2 (by decide)) true at he
  rw [majorityThree_squared_counterexample.1,
    majorityThree_squared_counterexample.2] at he
  norm_num at he

def fairBinaryBool : PMF Bool := PMF.bernoulli (1 / 2) (by norm_num)

def localTemperatureConditional (x : Bool) : PMF Bool :=
  if x then biasedBinarySource else fairBinaryBool

def twoStepPathSource : PMF (Bool × Bool) :=
  fairBinaryBool.bind (fun x => (localTemperatureConditional x).map (fun y => (x, y)))

/-- Apply the same square/temperature-1/2 transform to each conditional. -/
def locallySquaredPathSource : PMF (Bool × Bool) :=
  (powered fairBinaryBool 2 (by decide)).bind (fun x =>
    (powered (localTemperatureConditional x) 2 (by decide)).map (fun y => (x, y)))

theorem local_temperature_squared_counterexample :
    mass locallySquaredPathSource (true, true) = (1 / 10 : ℝ) ∧
      mass (powered twoStepPathSource 2 (by decide)) (true, true) = (2 / 19 : ℝ) := by
  constructor <;>
    norm_num [mass, locallySquaredPathSource, twoStepPathSource,
      localTemperatureConditional, PMF.bind_apply, PMF.map_apply,
      powered_apply, powerSum, tsum_fintype, fairBinaryBool,
      biasedBinarySource, PMF.bernoulli_apply, Fintype.sum_prod_type,
      ENNReal.toReal_sub_of_le] <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_pow,
      ENNReal.toReal_inv] <;>
    norm_num [ENNReal.toReal_sub_of_le]

theorem local_temperature_not_global_powering :
    locallySquaredPathSource ≠ powered twoStepPathSource 2 (by decide) := by
  intro h
  have he := congrArg (fun p : PMF (Bool × Bool) => mass p (true, true)) h
  change mass locallySquaredPathSource (true, true) =
    mass (powered twoStepPathSource 2 (by decide)) (true, true) at he
  rw [local_temperature_squared_counterexample.1,
    local_temperature_squared_counterexample.2] at he
  norm_num at he

end ProbabilityPowering

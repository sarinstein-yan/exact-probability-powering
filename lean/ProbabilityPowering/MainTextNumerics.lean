import ProbabilityPowering.UniformSquareCore
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

/-! # The displayed three-decimal uniform-square coefficient -/

namespace ProbabilityPowering

theorem uniform_square_coefficient_three_decimals :
    |(8 / 3 : ℝ) * Real.sqrt (Real.pi / 2) - 3.342| < 0.0005 := by
  have hs := Real.sq_sqrt (show 0 ≤ Real.pi / 2 by positivity)
  have hp := Real.sqrt_nonneg (Real.pi / 2)
  rw [abs_lt]
  constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]

end ProbabilityPowering

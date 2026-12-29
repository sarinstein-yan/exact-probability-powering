import ProbabilityPowering.UniformSubsetException
import ProbabilityPowering.TwoBlockImage
import ProbabilityPowering.ImageIteration
import ProbabilityPowering.RayleighIntegralValue

set_option autoImplicit false

/-! # The actual two-map singleton-image probability tends to one third -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

/-- Events agreeing off E have probabilities differing by at most the mass of E. -/
theorem measureReal_difference_le_exception {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B E : Set Ω)
    (h : ∀ ω, ω ∉ E → (ω ∈ A ↔ ω ∈ B)) : |μ.real A - μ.real B| ≤ μ.real E := by
  have hab : A ⊆ B ∪ E := by
    intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inr he
    · exact Or.inl ((h ω he).mp hω)
  have hba : B ⊆ A ∪ E := by
    intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inr he
    · exact Or.inl ((h ω he).mpr hω)
  have h₁ := (measureReal_mono (μ := μ) hab).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := μ) hba).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

local instance singletonImageSubsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

/-- forwardBlockImage index 1 means the image after the first TWO maps. -/
def uniformTwoBlockSingletonEvent (n : ℕ) : Set (ℕ → Fin (n + 1)) :=
  {ω | (forwardBlockImage (decodedBlocks 2 (by decide) ω) 1).card = 1}

theorem measurableSet_uniformTwoBlockSingletonEvent (n : ℕ) :
    MeasurableSet (uniformTwoBlockSingletonEvent n) :=
  ((Set.to_countable {S : Finset (Fin (n + 1)) | S.card = 1}).measurableSet).preimage
    ((measurable_forwardBlockImage 1).comp (measurable_decodedBlocks (by decide : 0 < 2)))

def uniformTwoBlockSingletonProbability (n : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real (uniformTwoBlockSingletonEvent n)

theorem uniformTwoBlockSingletonProbability_error (n : ℕ) :
    |uniformTwoBlockSingletonProbability n - uniformDisjointProbability n| ≤
      uniformSubsetExceptionProbability n := by
  apply measureReal_difference_le_exception (iidStream (uniformSource n))
    (uniformTwoBlockSingletonEvent n)
    {ω | Disjoint (oracleSeenExemptPair 2 (by decide) ω).1 (oracleSeenExemptPair 2 (by decide) ω).2}
    (uniformSubsetExceptionEvent n)
  intro ω hω
  exact forwardBlockImage_two_singleton_iff (decodedBlocks 2 (by decide) ω) hω

theorem uniformTwoBlockSingletonProbability_error_bound (n : ℕ) :
    |uniformTwoBlockSingletonProbability n - uniformDisjointProbability n| ≤
      2 / Real.sqrt ((n : ℝ) + 1) :=
  (uniformTwoBlockSingletonProbability_error n).trans (uniformSubsetExceptionProbability_le n)

theorem tendsto_uniformTwoBlockSingletonProbability_error :
    Tendsto (fun n => uniformTwoBlockSingletonProbability n - uniformDisjointProbability n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_uniformSquare_argument 2).eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (uniformTwoBlockSingletonProbability_error_bound n) hn

/-- The original uniform oracle's forward image after two maps is a singleton
with asymptotic probability one third. -/
theorem tendsto_uniformTwoBlockSingletonProbability :
    Tendsto uniformTwoBlockSingletonProbability atTop (𝓝 (1 / 3 : ℝ)) := by
  simpa only [sub_add_cancel, zero_add] using
    tendsto_uniformTwoBlockSingletonProbability_error.add tendsto_uniformDisjointProbability

end ProbabilityPowering

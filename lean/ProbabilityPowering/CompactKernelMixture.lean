import ProbabilityPowering.PositiveBoxCutoff

set_option autoImplicit false

/-! # Passing compact-uniform conditional kernels through weakly convergent sizes

The source probability spaces may vary with the population. Positivity of
the limiting size vector and continuous compact cutoffs control all tails;
uniform convergence is required only almost surely on each compact box.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Topology Classical

theorem integral_difference_le_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g c : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hc : Measurable c)
    (hfu : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hgu : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (hcu : ∀ ω, 0 ≤ c ω ∧ c ω ≤ 1) (ε : ℝ)
    (hbound : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ ε + 1 - c ω) :
    |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ| ≤ ε + 1 - ∫ ω, c ω ∂μ := by
  have hfi := integrable_of_unit_interval (μ := μ) hf hfu
  have hgi := integrable_of_unit_interval (μ := μ) hg hgu
  have hci := integrable_of_unit_interval (μ := μ) hc hcu
  calc
    _ = |∫ ω, f ω - g ω ∂μ| := by rw [integral_sub hfi hgi]
    _ ≤ ∫ ω, |f ω - g ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ε + 1 - c ω ∂μ :=
      integral_mono_ae (hfi.sub hgi).abs ((integrable_const _).sub hci) hbound
    _ = _ := by rw [integral_sub (integrable_const _) hci]; simp

def vectorPushforwardLaw {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Fin k → ℝ) (hX : Measurable X) :
    ProbabilityMeasure (Fin k → ℝ) :=
  ⟨μ.map X, Measure.isProbabilityMeasure_map hX.aemeasurable⟩

theorem tendsto_vector_kernel_integral {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (k : ℕ) (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → Fin k → ℝ) (hX : ∀ n, Measurable (X n))
    (ν : ProbabilityMeasure (Fin k → ℝ))
    (hweak : Tendsto (fun n => vectorPushforwardLaw k (μ n) (X n) (hX n)) atTop (𝓝 ν))
    (g : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
    Tendsto (fun n => ∫ ω, g (X n ω) ∂μ n) atTop
      (𝓝 (∫ x, g x ∂(ν : Measure (Fin k → ℝ)))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g
  change Tendsto (fun n => ∫ x, g x ∂(μ n).map (X n)) atTop
    (𝓝 (∫ x, g x ∂(ν : Measure (Fin k → ℝ)))) at h
  have he (n : ℕ) : (∫ x, g x ∂(μ n).map (X n)) = ∫ ω, g (X n ω) ∂μ n :=
    integral_map (hX n).aemeasurable g.continuous.measurable.aestronglyMeasurable
  simpa only [he] using h

theorem tendsto_compact_kernel_mixture {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (k : ℕ) (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Ω n → Fin k → ℝ) (hX : ∀ n, Measurable (X n))
    (q : (n : ℕ) → Ω n → ℝ) (hq : ∀ n, Measurable (q n))
    (hqu : ∀ n ω, 0 ≤ q n ω ∧ q n ω ≤ 1)
    (ν : ProbabilityMeasure (Fin k → ℝ))
    (hν : ∀ᵐ x ∂(ν : Measure (Fin k → ℝ)), ∀ i, 0 < x i)
    (hweak : Tendsto (fun n => vectorPushforwardLaw k (μ n) (X n) (hX n)) atTop (𝓝 ν))
    (g : BoundedContinuousFunction (Fin k → ℝ) ℝ) (hgu : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hlocal : ∀ m ε, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n,
      X n ω ∈ positiveCompactBox k m → |q n ω - g (X n ω)| ≤ ε) :
    Tendsto (fun n => ∫ ω, q n ω ∂μ n) atTop
      (𝓝 (∫ x, g x ∂(ν : Measure (Fin k → ℝ)))) := by
  have herror : Tendsto (fun n => (∫ ω, q n ω ∂μ n) - ∫ ω, g (X n ω) ∂μ n)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hcν := tendsto_integral_positiveBoxCutoff k ν hν
    obtain ⟨m, hm⟩ := (hcν.eventually (lt_mem_nhds (show 1 - ε / 4 < 1 by linarith))).exists
    have hc := tendsto_vector_kernel_integral k μ X hX ν hweak (boundedPositiveBoxCutoff k m)
    have hc' := hc.eventually (lt_mem_nhds
      (show (∫ x, positiveBoxCutoff k m x ∂(ν : Measure (Fin k → ℝ))) - ε / 4 <
        ∫ x, positiveBoxCutoff k m x ∂(ν : Measure (Fin k → ℝ)) by linarith))
    filter_upwards [hc', hlocal m (ε / 2) (by positivity)] with n hn hloc
    rw [Real.dist_eq, sub_zero]
    have hb : ∀ᵐ ω ∂μ n, |q n ω - g (X n ω)| ≤ ε / 2 + 1 - positiveBoxCutoff k m (X n ω) := by
      filter_upwards [hloc] with ω hω
      by_cases hin : X n ω ∈ positiveCompactBox k m
      · have := hω hin
        linarith [(positiveBoxCutoff_unit k m (X n ω)).2]
      · rw [positiveBoxCutoff_zero_off_box k m (X n ω) hin]
        have hdiff : |q n ω - g (X n ω)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hqu n ω).1, (hgu (X n ω)).2],
            by linarith [(hqu n ω).2, (hgu (X n ω)).1]⟩
        linarith
    have hbound := integral_difference_le_cutoff (μ n) (q n) (fun ω => g (X n ω))
      (fun ω => positiveBoxCutoff k m (X n ω)) (hq n) (g.continuous.measurable.comp (hX n))
      ((continuous_positiveBoxCutoff k m).measurable.comp (hX n)) (hqu n)
      (fun ω => hgu (X n ω)) (fun ω => positiveBoxCutoff_unit k m (X n ω)) (ε / 2) hb
    change (∫ x, positiveBoxCutoff k m x ∂(ν : Measure (Fin k → ℝ))) - ε / 4 <
      ∫ ω, positiveBoxCutoff k m (X n ω) ∂μ n at hn
    linarith
  have hg := tendsto_vector_kernel_integral k μ X hX ν hweak g
  simpa only [sub_add_cancel, zero_add] using herror.add hg

end ProbabilityPowering

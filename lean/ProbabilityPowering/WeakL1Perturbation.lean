import ProbabilityPowering.UniformCollisionLimit

set_option autoImplicit false

/-! # Survival limits preserved by an ordered vanishing L1 gap

The sample space may vary with the source size. No common coupling of
different source sizes and no independence within one coupling is assumed.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem measureReal_tail_ordered_L1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (hgf : ∀ ω, g ω ≤ f ω) (hi : Integrable (fun ω => f ω - g ω) μ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | t + ε < f ω} - (∫ ω, f ω - g ω ∂μ) / ε ≤ μ.real {ω | t < g ω} ∧
      μ.real {ω | t < g ω} ≤ μ.real {ω | t < f ω} := by
  have hnn : ∀ ω, 0 ≤ f ω - g ω := fun ω => sub_nonneg.mpr (hgf ω)
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hnn) hi ε
  have hb : μ.real {ω | ε ≤ |f ω - g ω|} ≤ (∫ ω, f ω - g ω ∂μ) / ε := by
    simp_rw [abs_of_nonneg (hnn _)]
    exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hm)
  constructor
  · have h := (measureReal_tail_perturbation μ f g t ε).1
    linarith
  · exact measureReal_mono (μ := μ) (fun ω hω => lt_of_lt_of_le hω (hgf ω)) (measure_ne_top _ _)

theorem tendsto_survival_of_ordered_L1 {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (f g : ∀ n, Ω n → ℝ)
    (hgf : ∀ n ω, g n ω ≤ f n ω)
    (hi : ∀ n, Integrable (fun ω => f n ω - g n ω) (μ n))
    (hgap : Tendsto (fun n => ∫ ω, f n ω - g n ω ∂μ n) atTop (𝓝 0))
    (S : ℝ → ℝ) (hS : Continuous S)
    (hf : ∀ t, Tendsto (fun n => (μ n).real {ω | t < f n ω}) atTop (𝓝 (S t)))
    (t : ℝ) :
    Tendsto (fun n => (μ n).real {ω | t < g n ω}) atTop (𝓝 (S t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : Tendsto (fun ε : ℝ => S (t + ε)) (𝓝 0) (𝓝 (S t)) := by
      have hc' : Continuous (fun ε : ℝ => S (t + ε)) :=
        hS.comp (continuous_const.add continuous_id)
      simpa only [add_zero] using hc'.tendsto 0
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ a < S (t + ε) := by
      filter_upwards [self_mem_nhdsWithin,
        (hc.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds] with ε hε he
      exact ⟨hε, he⟩
    obtain ⟨ε, hε, haε⟩ := hevent.exists
    have hl : Tendsto (fun n => (μ n).real {ω | t + ε < f n ω} -
        (∫ ω, f n ω - g n ω ∂μ n) / ε) atTop (𝓝 (S (t + ε))) := by
      simpa only [zero_div, sub_zero] using (hf (t + ε)).sub (hgap.div_const ε)
    filter_upwards [hl.eventually (lt_mem_nhds haε)] with n hn
    exact lt_of_lt_of_le hn (measureReal_tail_ordered_L1 (μ n) (f n) (g n) (hgf n) (hi n) t hε).1
  · intro b hb
    filter_upwards [(hf t).eventually (gt_mem_nhds hb)] with n hn
    have h := (measureReal_tail_ordered_L1 (μ n) (f n) (g n) (hgf n) (hi n) t
      (show (0 : ℝ) < 1 by norm_num)).2
    exact lt_of_le_of_lt h hn

end ProbabilityPowering

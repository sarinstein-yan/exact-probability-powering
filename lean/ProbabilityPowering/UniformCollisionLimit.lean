import ProbabilityPowering.UniformClockApproximation

set_option autoImplicit false

/-! # Rayleigh survival limit for the original discrete collision index -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem measureReal_tail_perturbation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (t ε : ℝ) :
    μ.real {z | t + ε < X z} - μ.real {z | ε ≤ |X z - Y z|} ≤ μ.real {z | t < Y z} ∧
      μ.real {z | t < Y z} ≤ μ.real {z | t - ε < X z} + μ.real {z | ε ≤ |X z - Y z|} := by
  constructor
  · have hs : {z | t + ε < X z} ⊆ {z | t < Y z} ∪ {z | ε ≤ |X z - Y z|} := by
      intro z hz
      change t + ε < X z at hz
      by_cases he : ε ≤ |X z - Y z|
      · exact Or.inr he
      · have hd := (abs_lt.mp (lt_of_not_ge he)).2
        exact Or.inl (by change t < Y z; linarith)
    have h := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
    linarith
  · apply le_trans (measureReal_mono (μ := μ) ?_) (measureReal_union_le _ _)
    intro z hz
    change t < Y z at hz
    by_cases he : ε ≤ |X z - Y z|
    · exact Or.inr he
    · have hd := (abs_lt.mp (lt_of_not_ge he)).1
      exact Or.inl (by change t - ε < X z; linarith)

def uniformCollisionSurvival (n : ℕ) (t : ℝ) : ℝ :=
  (iidStream (uniformSource n)).real {ω | t < uniformCollisionIndex n ω}

theorem uniformCollisionSurvival_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ uniformCollisionSurvival n t := measureReal_nonneg

theorem uniformCollisionIndex_clocked_survival (n : ℕ) (t : ℝ) :
    (clockedOracleLaw (uniformSource n)).real {z | t < uniformCollisionIndex n z.1} =
      uniformCollisionSurvival n t := by
  have hm : MeasurableSet {ω | t < uniformCollisionIndex n ω} :=
    measurableSet_lt measurable_const (measurable_uniformCollisionIndex n)
  change (clockedOracleLaw (uniformSource n)
    (Prod.fst ⁻¹' {ω | t < uniformCollisionIndex n ω})).toReal = _
  rw [← Measure.map_apply measurable_fst hm, clockedOracle_label_law]
  rfl

theorem uniformCollisionSurvival_sandwich (n : ℕ) {t ε : ℝ}
    (hε : 0 < ε) (hεt : ε < t) :
    uniformSquareSurvival n (t + ε) - uniformClockErrorProbability n ε ≤
        uniformCollisionSurvival n t ∧
      uniformCollisionSurvival n t ≤
        uniformSquareSurvival n (t - ε) + uniformClockErrorProbability n ε := by
  have h := measureReal_tail_perturbation (clockedOracleLaw (uniformSource n))
    (uniformCollisionClock n) (fun z => uniformCollisionIndex n z.1) t ε
  simp only [uniformCollisionClock_sub_index] at h
  rw [uniformCollisionClock_survival n (by linarith),
    uniformCollisionClock_survival n (by linarith), uniformCollisionIndex_clocked_survival] at h
  exact h

/-- Positive thresholds: transfer the clocked limit through a vanishing error. -/
theorem tendsto_uniformCollisionSurvival_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => uniformCollisionSurvival n t) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : Tendsto (fun ε : ℝ => Real.exp (-((t + ε) ^ 2 / 2))) (𝓝 0)
        (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
      have h : Continuous (fun ε : ℝ => Real.exp (-((t + ε) ^ 2 / 2))) := by fun_prop
      simpa only [add_zero] using h.tendsto 0
    have hnear := hc.eventually (lt_mem_nhds ha)
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < ε ∧ ε < t ∧ a < Real.exp (-((t + ε) ^ 2 / 2)) := by
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        hnear.filter_mono nhdsWithin_le_nhds] with ε hε hεt hεa
      exact ⟨hε, hεt, hεa⟩
    obtain ⟨ε, hε, hεt, hεa⟩ := hevent.exists
    have hlim : Tendsto (fun n : ℕ => uniformSquareSurvival n (t + ε) -
        uniformClockErrorProbability n ε) atTop (𝓝 (Real.exp (-((t + ε) ^ 2 / 2)))) := by
      simpa only [sub_zero] using
        (tendsto_uniformSquareSurvival (show 0 ≤ t + ε by linarith)).sub
          (tendsto_uniformClockErrorProbability hε)
    filter_upwards [hlim.eventually (lt_mem_nhds hεa)] with n hn
    exact lt_of_lt_of_le hn (uniformCollisionSurvival_sandwich n hε hεt).1
  · intro b hb
    have hc : Tendsto (fun ε : ℝ => Real.exp (-((t - ε) ^ 2 / 2))) (𝓝 0)
        (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
      have h : Continuous (fun ε : ℝ => Real.exp (-((t - ε) ^ 2 / 2))) := by fun_prop
      simpa only [sub_zero] using h.tendsto 0
    have hnear := hc.eventually (gt_mem_nhds hb)
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < ε ∧ ε < t ∧ Real.exp (-((t - ε) ^ 2 / 2)) < b := by
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        hnear.filter_mono nhdsWithin_le_nhds] with ε hε hεt hεb
      exact ⟨hε, hεt, hεb⟩
    obtain ⟨ε, hε, hεt, hεb⟩ := hevent.exists
    have hlim : Tendsto (fun n : ℕ => uniformSquareSurvival n (t - ε) +
        uniformClockErrorProbability n ε) atTop (𝓝 (Real.exp (-((t - ε) ^ 2 / 2)))) := by
      simpa only [add_zero] using
        (tendsto_uniformSquareSurvival (show 0 ≤ t - ε by linarith)).add
          (tendsto_uniformClockErrorProbability hε)
    filter_upwards [hlim.eventually (gt_mem_nhds hεb)] with n hn
    exact lt_of_le_of_lt (uniformCollisionSurvival_sandwich n hε hεt).2 hn

theorem uniformCollisionIndex_ae_pos (n : ℕ) :
    ∀ᵐ ω ∂iidStream (uniformSource n), 0 < uniformCollisionIndex n ω := by
  filter_upwards [iidStream_ae_collisionTime_finite (uniformSource n) 2] with ω hω
  cases hj : collisionTime 2 ω with
  | top => exact False.elim (hω hj)
  | coe j =>
    have hjpos : 0 < j := by
      by_contra h
      have hj0 : j = 0 := by omega
      have hle : collisionTime 2 ω ≤ (0 : ℕ) := by
        rw [hj, hj0]
        exact le_rfl
      obtain ⟨a, ha⟩ := (collisionTime_le_iff ω 2 0).mp hle
      simp [samples] at ha
    have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    unfold uniformCollisionIndex
    rw [hj]
    change 0 < (j : ℝ≥0∞).toReal / Real.sqrt ((n : ℝ) + 1)
    rw [ENNReal.toReal_natCast]
    exact div_pos (by exact_mod_cast hjpos) hs

theorem uniformCollisionSurvival_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    uniformCollisionSurvival n t = 1 := by
  have hae : ∀ᵐ ω ∂iidStream (uniformSource n), t < uniformCollisionIndex n ω :=
    (uniformCollisionIndex_ae_pos n).mono (fun ω hω => lt_of_le_of_lt ht hω)
  have hp : iidStream (uniformSource n) {ω | t < uniformCollisionIndex n ω} = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (measurable_uniformCollisionIndex n))).mp hae
  rw [uniformCollisionSurvival, measureReal_def, hp, ENNReal.toReal_one]

/-- The original discrete collision survival limit, including the zero endpoint. -/
theorem tendsto_uniformCollisionSurvival {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => uniformCollisionSurvival n t) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa only [uniformCollisionSurvival_of_nonpos _ (le_refl 0), zero_pow (by decide : 2 ≠ 0),
      zero_div, neg_zero, Real.exp_zero] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  · exact tendsto_uniformCollisionSurvival_pos ht

end ProbabilityPowering

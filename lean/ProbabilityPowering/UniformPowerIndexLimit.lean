import ProbabilityPowering.UniformPowerApproximation
import ProbabilityPowering.UniformCollisionLimit

set_option autoImplicit false

/-! # General fixed-power survival limit for actual discrete oracle draws -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def uniformPowerIndexSurvival (n k : ℕ) (t : ℝ) : ℝ :=
  (iidStream (uniformSource n)).real {ω | t < uniformPowerIndex n k ω}

theorem uniformPowerIndex_clocked_survival (n k : ℕ) (t : ℝ) :
    (clockedOracleLaw (uniformSource n)).real {z | t < uniformPowerIndex n k z.1} =
      uniformPowerIndexSurvival n k t := by
  have hm : MeasurableSet {ω | t < uniformPowerIndex n k ω} :=
    measurableSet_lt measurable_const (measurable_uniformPowerIndex n k)
  change (clockedOracleLaw (uniformSource n)
    (Prod.fst ⁻¹' {ω | t < uniformPowerIndex n k ω})).toReal = _
  rw [← Measure.map_apply measurable_fst hm, clockedOracle_label_law]
  rfl

theorem uniformPowerIndexSurvival_sandwich (n k : ℕ) (hk : 0 < k) {t ε : ℝ}
    (hε : 0 < ε) (hεt : ε < t) :
    uniformPowerSurvival n k (t + ε) - uniformPowerErrorProbability n k ε ≤
        uniformPowerIndexSurvival n k t ∧
      uniformPowerIndexSurvival n k t ≤
        uniformPowerSurvival n k (t - ε) + uniformPowerErrorProbability n k ε := by
  have h := measureReal_tail_perturbation (clockedOracleLaw (uniformSource n))
    (uniformPowerClock n k) (fun z => uniformPowerIndex n k z.1) t ε
  simp only [uniformPowerClock_sub_index] at h
  rw [uniformPowerClock_survival n k hk (by linarith),
    uniformPowerClock_survival n k hk (by linarith), uniformPowerIndex_clocked_survival] at h
  exact h

theorem tendsto_uniformPowerIndexSurvival_pos (k : ℕ) (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => uniformPowerIndexSurvival n k t) atTop
      (𝓝 (Real.exp (-(t ^ k / (k.factorial : ℝ))))) := by
  have hk0 : 0 < k := by omega
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : Tendsto (fun ε : ℝ => Real.exp (-((t + ε) ^ k / (k.factorial : ℝ)))) (𝓝 0)
        (𝓝 (Real.exp (-(t ^ k / (k.factorial : ℝ))))) := by
      have h : Continuous (fun ε : ℝ => Real.exp (-((t + ε) ^ k / (k.factorial : ℝ)))) := by
        fun_prop
      simpa only [add_zero] using h.tendsto 0
    have hnear := hc.eventually (lt_mem_nhds ha)
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < ε ∧ ε < t ∧ a < Real.exp (-((t + ε) ^ k / (k.factorial : ℝ))) := by
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        hnear.filter_mono nhdsWithin_le_nhds] with ε hε hεt hεa
      exact ⟨hε, hεt, hεa⟩
    obtain ⟨ε, hε, hεt, hεa⟩ := hevent.exists
    have hlim : Tendsto (fun n : ℕ => uniformPowerSurvival n k (t + ε) -
        uniformPowerErrorProbability n k ε) atTop
        (𝓝 (Real.exp (-((t + ε) ^ k / (k.factorial : ℝ))))) := by
      simpa only [sub_zero] using
        (tendsto_uniformPowerSurvival k hk0 (show 0 ≤ t + ε by linarith)).sub
          (tendsto_uniformPowerErrorProbability k hk hε)
    filter_upwards [hlim.eventually (lt_mem_nhds hεa)] with n hn
    exact lt_of_lt_of_le hn (uniformPowerIndexSurvival_sandwich n k hk0 hε hεt).1
  · intro b hb
    have hc : Tendsto (fun ε : ℝ => Real.exp (-((t - ε) ^ k / (k.factorial : ℝ)))) (𝓝 0)
        (𝓝 (Real.exp (-(t ^ k / (k.factorial : ℝ))))) := by
      have h : Continuous (fun ε : ℝ => Real.exp (-((t - ε) ^ k / (k.factorial : ℝ)))) := by
        fun_prop
      simpa only [sub_zero] using h.tendsto 0
    have hnear := hc.eventually (gt_mem_nhds hb)
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < ε ∧ ε < t ∧ Real.exp (-((t - ε) ^ k / (k.factorial : ℝ))) < b := by
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,
        hnear.filter_mono nhdsWithin_le_nhds] with ε hε hεt hεb
      exact ⟨hε, hεt, hεb⟩
    obtain ⟨ε, hε, hεt, hεb⟩ := hevent.exists
    have hlim : Tendsto (fun n : ℕ => uniformPowerSurvival n k (t - ε) +
        uniformPowerErrorProbability n k ε) atTop
        (𝓝 (Real.exp (-((t - ε) ^ k / (k.factorial : ℝ))))) := by
      simpa only [add_zero] using
        (tendsto_uniformPowerSurvival k hk0 (show 0 ≤ t - ε by linarith)).add
          (tendsto_uniformPowerErrorProbability k hk hε)
    filter_upwards [hlim.eventually (gt_mem_nhds hεb)] with n hn
    exact lt_of_le_of_lt (uniformPowerIndexSurvival_sandwich n k hk0 hε hεt).2 hn

theorem uniformPowerIndex_ae_pos (n k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream (uniformSource n), 0 < uniformPowerIndex n k ω := by
  filter_upwards [iidStream_ae_collisionTime_finite (uniformSource n) k] with ω hω
  cases hj : collisionTime k ω with
  | top => exact False.elim (hω hj)
  | coe j =>
    have hjpos : 0 < j := by
      by_contra h
      have hj0 : j = 0 := by omega
      have hle : collisionTime k ω ≤ (0 : ℕ) := by
        rw [hj, hj0]
        exact le_rfl
      obtain ⟨a, ha⟩ := (collisionTime_le_iff ω k 0).mp hle
      simp only [samples, List.ofFn_zero, List.count_nil] at ha
      omega
    unfold uniformPowerIndex
    rw [hj]
    change 0 < (j : ℝ≥0∞).toReal / uniformPowerScale n k
    rw [ENNReal.toReal_natCast]
    exact div_pos (by exact_mod_cast hjpos) (uniformPowerScale_pos n k)

theorem uniformPowerIndexSurvival_of_nonpos (n k : ℕ) (hk : 0 < k) {t : ℝ} (ht : t ≤ 0) :
    uniformPowerIndexSurvival n k t = 1 := by
  have hae : ∀ᵐ ω ∂iidStream (uniformSource n), t < uniformPowerIndex n k ω :=
    (uniformPowerIndex_ae_pos n k hk).mono (fun _ hω => lt_of_le_of_lt ht hω)
  have hp : iidStream (uniformSource n) {ω | t < uniformPowerIndex n k ω} = 1 :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_lt measurable_const (measurable_uniformPowerIndex n k))).mp hae
  rw [uniformPowerIndexSurvival, measureReal_def, hp, ENNReal.toReal_one]

theorem tendsto_uniformPowerIndexSurvival (k : ℕ) (hk : 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => uniformPowerIndexSurvival n k t) atTop
      (𝓝 (Real.exp (-(t ^ k / (k.factorial : ℝ))))) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa only [uniformPowerIndexSurvival_of_nonpos _ k (by omega) (le_refl 0),
      zero_pow (by omega : k ≠ 0), zero_div, neg_zero, Real.exp_zero] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  · exact tendsto_uniformPowerIndexSurvival_pos k hk ht

end ProbabilityPowering

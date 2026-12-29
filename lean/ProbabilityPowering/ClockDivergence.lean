import ProbabilityPowering.ExponentialClocks

set_option autoImplicit false

/-! # Exponential arrival times cannot accumulate at a finite time -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

theorem unitExp_Ioi {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, ← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, if_pos ht, one_mul]
  have he : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 he]
  congr 1
  ring

theorem exponentialClocks_large_measure (n : ℕ) :
    exponentialClocks {ξ | 1 < ξ n} = ENNReal.ofReal (Real.exp (-1)) := by
  change exponentialClocks ((fun ξ => ξ n) ⁻¹' Ioi (1 : ℝ)) = _
  rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi,
    exponentialClocks_eval, unitExp_Ioi zero_le_one]

theorem exponentialClocks_ae_frequently_large :
    ∀ᵐ ξ ∂exponentialClocks, ∃ᶠ n in atTop, 1 < ξ n := by
  let E : ℕ → Set (ℕ → ℝ) := fun n => {ξ | 1 < ξ n}
  have hm : ∀ n, MeasurableSet (E n) :=
    fun n => measurableSet_lt measurable_const (measurable_pi_apply n)
  have hind : iIndepSet E exponentialClocks := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro s
    exact exponentialClocks_independent.measure_inter_preimage_eq_mul s
      (sets := fun _ => Ioi (1 : ℝ)) (fun _ _ => measurableSet_Ioi)
  have hsum : (∑' n, exponentialClocks (E n)) = ⊤ := by
    simp only [E, exponentialClocks_large_measure]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
  have hbc := measure_limsup_eq_one hm hind hsum
  have hae : ∀ᵐ ξ ∂exponentialClocks, ξ ∈ limsup E atTop :=
    (ae_iff_prob_eq_one (by measurability)).mpr hbc
  filter_upwards [hae] with ξ hξ
  simpa only [E, Set.mem_setOf_eq] using
    (mem_limsup_iff_frequently_mem (s := E) (a := ξ)).mp hξ

theorem clockPrefix_mono {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n) : Monotone (clockPrefix ξ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [clockPrefix_succ]
  exact le_add_of_nonneg_right (hξ n)

theorem clockPrefix_unbounded {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n)
    (hlarge : ∃ᶠ n in atTop, 1 < ξ n) : ∀ m : ℕ, ∃ n, (m : ℝ) ≤ clockPrefix ξ n := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨r, hnr, hr⟩ := frequently_atTop.mp hlarge n
    have hm := clockPrefix_mono hξ hnr
    refine ⟨r + 1, ?_⟩
    rw [clockPrefix_succ]
    push_cast
    linarith

theorem clockPrefix_tendsto_atTop {ξ : ℕ → ℝ} (hξ : ∀ n, 0 ≤ ξ n)
    (hlarge : ∃ᶠ n in atTop, 1 < ξ n) : Tendsto (clockPrefix ξ) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨n, hn⟩ := clockPrefix_unbounded hξ hlarge m
  exact ⟨n, fun r hnr => hm.trans (hn.trans (clockPrefix_mono hξ hnr))⟩

def ValidClocks (ξ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < ξ n) ∧ Tendsto (clockPrefix ξ) atTop atTop

theorem exponentialClocks_ae_valid : ∀ᵐ ξ ∂exponentialClocks, ValidClocks ξ := by
  filter_upwards [exponentialClocks_ae_pos, exponentialClocks_ae_frequently_large] with ξ hp hf
  exact ⟨hp, clockPrefix_tendsto_atTop (fun n => (hp n).le) hf⟩

theorem ValidClocks.exists_after {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) (t : ℝ) :
    ∃ n, t < clockPrefix ξ (n + 1) := by
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp hξ.2) (t + 1)
  refine ⟨n, ?_⟩
  have h := hn (n + 1) (Nat.le_succ n)
  linarith

end ProbabilityPowering

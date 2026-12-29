import ProbabilityPowering.ErlangClocks
import ProbabilityPowering.ArrivalCount

set_option autoImplicit false

/-! # Poisson arrival counts of the constructed exponential clock stream -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

theorem hasDerivAt_collisionPhi_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (collisionPhi (n + 1))
      (-(Real.exp (-x) * x ^ n / (n.factorial : ℝ))) x := by
  convert ((hasDerivAt_id x).neg.exp).mul (hasDerivAt_expPartial_succ n x) using 1
  rw [expPartial_succ]
  simp only [Pi.neg_apply, id_eq]
  ring

theorem integral_erlangTerm_Icc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : ℝ in Icc 0 t, Real.exp (-x) * x ^ n / (n.factorial : ℝ)) =
      1 - collisionPhi (n + 1) t := by
  have hd (x : ℝ) : HasDerivAt (fun x => -collisionPhi (n + 1) x)
      (Real.exp (-x) * x ^ n / (n.factorial : ℝ)) x := by
    simpa only [neg_neg] using (hasDerivAt_collisionPhi_succ n x).neg
  have hi : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ n / (n.factorial : ℝ)) volume 0 t :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (-x) * x ^ n / (n.factorial : ℝ))).intervalIntegrable 0 t
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  have hz : collisionPhi (n + 1) 0 = 1 := by
    rw [collisionPhi, expPartial_at_zero (n + 1) (Nat.succ_pos n)]
    simp
  rw [hz]
  ring

theorem erlangMeasure_Iic (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    erlangMeasure n (Iic t) = ENNReal.ofReal (1 - collisionPhi (n + 1) t) := by
  have he : erlangDensity n = (Ici (0 : ℝ)).indicator
      (fun x => ENNReal.ofReal (Real.exp (-x) * x ^ n / (n.factorial : ℝ))) := by
    funext x
    simp only [erlangDensity, Set.indicator, mem_Ici]
  rw [erlangMeasure, withDensity_apply _ measurableSet_Iic, he,
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, Ici_inter_Iic]
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n / (n.factorial : ℝ)) (Icc 0 t) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (-x) * x ^ n / (n.factorial : ℝ))).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_erlangTerm_Icc n ht]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 n)) (by positivity)

theorem erlangMeasure_Ioi (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    erlangMeasure n (Ioi t) = ENNReal.ofReal (collisionPhi (n + 1) t) := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ, erlangMeasure_Iic n ht]
  have hphi : 0 ≤ 1 - collisionPhi (n + 1) t := sub_nonneg.mpr (collisionPhi_le_one _ ht)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hphi]
  congr 1
  ring

theorem exponentialClocks_count_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    exponentialClocks {ξ | clockCount ξ t ≤ n} = ENNReal.ofReal (collisionPhi (n + 1) t) := by
  calc
    exponentialClocks {ξ | clockCount ξ t ≤ n} =
        exponentialClocks {ξ | t < clockPrefix ξ (n + 1)} := by
      apply measure_congr
      apply eventuallyEq_set.mpr
      filter_upwards [exponentialClocks_ae_valid] with ξ hξ
      exact clockCount_le_iff (fun r => (hξ.1 r).le) t n
    _ = erlangMeasure n (Ioi t) := by
      change exponentialClocks ((fun ξ => clockPrefix ξ (n + 1)) ⁻¹' Ioi t) = _
      rw [← Measure.map_apply (measurable_clockPrefix (n + 1)) measurableSet_Ioi,
        clockPrefix_erlang_law]
    _ = ENNReal.ofReal (collisionPhi (n + 1) t) := erlangMeasure_Ioi n ht

theorem clockCount_succ_event (t : ℝ) (n : ℕ) :
    {ξ : ℕ → ℝ | clockCount ξ t = ((n + 1 : ℕ) : WithTop ℕ)} =
      {ξ | clockCount ξ t ≤ ((n + 1 : ℕ) : WithTop ℕ)} \ {ξ | clockCount ξ t ≤ n} := by
  ext ξ
  change clockCount ξ t = ((n + 1 : ℕ) : WithTop ℕ) ↔
    clockCount ξ t ≤ ((n + 1 : ℕ) : WithTop ℕ) ∧ ¬ clockCount ξ t ≤ n
  constructor
  · intro h
    refine ⟨le_of_eq h, ?_⟩
    intro hn
    rw [h] at hn
    exact Nat.not_succ_le_self n (by exact_mod_cast hn)
  · rintro ⟨hn1, hn⟩
    have hlt : (n : WithTop ℕ) < clockCount ξ t := lt_of_not_ge hn
    have hge := (ENat.add_one_le_iff (ENat.coe_ne_top n)).mpr hlt
    exact le_antisymm hn1 (by simpa only [Nat.cast_add, Nat.cast_one] using hge)

theorem exponentialClocks_count_mass (t : ℝ≥0) (n : ℕ) :
    exponentialClocks {ξ | clockCount ξ t = n} = poissonPMF t n := by
  cases n with
  | zero =>
    have he : {ξ : ℕ → ℝ | clockCount ξ t = (0 : ℕ)} = {ξ | clockCount ξ t ≤ (0 : ℕ)} := by
      ext ξ
      change clockCount ξ t = (0 : WithTop ℕ) ↔ clockCount ξ t ≤ 0
      exact ⟨fun h => le_of_eq h, fun h => le_antisymm h (by exact bot_le)⟩
    rw [he, exponentialClocks_count_le t t.coe_nonneg 0]
    change ENNReal.ofReal (collisionPhi 1 t) =
      ENNReal.ofReal (Real.exp (-(t : ℝ)) * (t : ℝ) ^ 0 / (Nat.factorial 0 : ℝ))
    simp [collisionPhi, expPartial]
  | succ n =>
    rw [clockCount_succ_event]
    have hsub : {ξ : ℕ → ℝ | clockCount ξ t ≤ n} ⊆
        {ξ | clockCount ξ t ≤ ((n + 1 : ℕ) : WithTop ℕ)} := by
      intro ξ hξ
      change clockCount ξ t ≤ n at hξ
      exact hξ.trans (by exact_mod_cast Nat.le_succ n)
    rw [measure_diff hsub (measurableSet_clockCount_le t n).nullMeasurableSet (measure_ne_top _ _),
      exponentialClocks_count_le t t.coe_nonneg, exponentialClocks_count_le t t.coe_nonneg]
    change ENNReal.ofReal (collisionPhi (n + 1 + 1) t) - ENNReal.ofReal (collisionPhi (n + 1) t) =
      ENNReal.ofReal (Real.exp (-(t : ℝ)) * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
    rw [← ENNReal.ofReal_sub _ (collisionPhi_pos (n + 1) (by omega) t.coe_nonneg).le]
    congr 1
    rw [collisionPhi, collisionPhi, expPartial_succ (n + 1)]
    ring

end ProbabilityPowering

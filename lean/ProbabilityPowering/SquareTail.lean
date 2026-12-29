import ProbabilityPowering.SquareExemptionProbability
import ProbabilityPowering.TailMean
import ProbabilityPowering.UniformCost

set_option autoImplicit false

/-! # The square-case capped tail and the constant 691/64 -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

local instance squareTailFinsetMeasurable : MeasurableSpace (Finset α) := ⊤

theorem square_forwardImage_mean_step (p : PMF α) (n : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (n + 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p 2 (by decide))) ≤
        ENNReal.ofReal (2 / Real.exp 1) *
          ∫⁻ σ, (((forwardBlockImage σ n).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw p 2 (by decide)) := by
  let r := collisionBlockLaw p 2 (by decide)
  let μ := iidStream r
  let f := fun σ : ℕ → CollisionBlock α 2 => forwardBlockImage σ n
  let g := fun σ : ℕ → CollisionBlock α 2 => σ (n + 1)
  let v : Finset α × CollisionBlock α 2 → ℝ≥0∞ :=
    fun w => (((w.1.image w.2.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
  have hf : Measurable f := measurable_forwardBlockImage n
  have hg : Measurable g := measurable_pi_apply (n + 1)
  have hv : Measurable v := measurable_of_countable v
  have hmap : μ.map (fun σ => (f σ, g σ)) = (μ.map f).prod r.toMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp
      (forwardBlockImage_indep_next p (by decide : 0 < 2) n)]
    congr 1
    exact Measure.infinitePi_map_eval _ (n + 1)
  calc
    _ = ∫⁻ w, v w ∂(μ.map f).prod r.toMeasure := by
      rw [← hmap, lintegral_map hv (hf.prodMk hg)]
      apply lintegral_congr
      intro σ
      rw [forwardBlockImage_succ]
    _ = ∫⁻ σ, ∫⁻ B, v (f σ, B) ∂r.toMeasure ∂μ := by
      rw [lintegral_prod _ hv.aemeasurable, lintegral_map hv.lintegral_prod_right' hf]
    _ ≤ ∫⁻ σ, ENNReal.ofReal (2 / Real.exp 1) *
        (((forwardBlockImage σ n).card - 1 : ℕ) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro σ
      exact blockImage_excess_mean_le p (by decide) _
        (fun _ _ hxz => square_pair_separation_probability_le p hxz)
        (forwardBlockImage σ n) (forwardBlockImage_nonempty σ n)
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_forwardBlockImage_excess n)]

theorem square_forwardImage_geometric_mean (p : PMF α) (l : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p 2 (by decide))) ≤
        4 * ENNReal.ofReal (2 / Real.exp 1) ^ l := by
  induction l with
  | zero =>
    have h := forwardBlockImage_collision_mean_le p (by decide : 2 ≤ 2)
    norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_self, zero_add,
      show 2 - 1 = 1 by decide, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_cast] at h
    simpa only [Nat.add_zero, pow_zero, mul_one] using h
  | succ l ih =>
    calc
      _ ≤ ENNReal.ofReal (2 / Real.exp 1) *
          ∫⁻ σ, (((forwardBlockImage σ (1 + l)).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw p 2 (by decide)) := by
        simpa only [Nat.add_assoc] using square_forwardImage_mean_step p (1 + l)
      _ ≤ ENNReal.ofReal (2 / Real.exp 1) * (4 * ENNReal.ofReal (2 / Real.exp 1) ^ l) :=
        mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ]; ring

theorem square_cftpTime_tail (p : PMF α) (l : ℕ) :
    iidStream (collisionBlockLaw p 2 (by decide)) {σ | (2 + l : ℕ) < cftpTime σ} ≤
      min 1 (4 * ENNReal.ofReal (2 / Real.exp 1) ^ l) := by
  apply le_min prob_le_one
  rw [show 2 + l = (1 + l) + 1 by omega, cftpTime_tail_eq_forwardImage]
  apply le_trans _ (square_forwardImage_geometric_mean p l)
  apply meas_le_lintegral₀ (measurable_forwardBlockImage_excess (1 + l)).aemeasurable
  intro σ hσ
  have hn : 1 ≤ (forwardBlockImage σ (1 + l)).card - 1 := by
    change 1 < (forwardBlockImage σ (1 + l)).card at hσ
    omega
  exact_mod_cast hn

theorem square_meanMapCount_le_capped_series (p : PMF α) :
    meanMapCount p 2 (by decide) ≤
      2 + ∑' l : ℕ, min 1 (4 * ENNReal.ofReal (2 / Real.exp 1) ^ l) :=
  meanMapCount_le_of_tail p (by decide) 2 _ (square_cftpTime_tail p)

theorem square_capped_series_le :
    (2 : ℝ≥0∞) + ∑' l : ℕ, min 1 (4 * ENNReal.ofReal (2 / Real.exp 1) ^ l) ≤
      691 / 64 := by
  let f := fun l : ℕ => min (1 : ℝ≥0∞) (4 * ENNReal.ofReal (2 / Real.exp 1) ^ l)
  have he := (ENNReal.summable (f := fun n => f (n + 5))).sum_add_tsum_nat_add'
  have hr : ENNReal.ofReal (2 / Real.exp 1) ≤ (3 : ℝ≥0∞) / 4 := by
    have h := ENNReal.ofReal_le_ofReal square_pair_rho_lt_three_quarters.le
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_ofNat] using h
  change 2 + ∑' l, f l ≤ _
  rw [← he]
  calc
    _ ≤ 2 + (5 + ∑' n : ℕ, (4 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ (n + 5)) := by
      apply add_le_add le_rfl
      apply add_le_add
      · calc
          (∑ n ∈ Finset.range 5, f n) ≤ ∑ _n ∈ Finset.range 5, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum (fun _ _ => min_le_left _ _)
          _ = 5 := by norm_num
      · exact ENNReal.tsum_le_tsum (fun n => (min_le_right _ _).trans
          (mul_le_mul' le_rfl (pow_le_pow_left' hr _)))
    _ = _ := by
      simp_rw [pow_add, ← mul_assoc]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hn : (1 - (3 : ℝ≥0) / 4) ≠ 0 := by norm_num [NNReal.sub_def]
      have heq : (2 : ℝ≥0) + (5 + 4 * (1 - (3 : ℝ≥0) / 4)⁻¹ * ((3 : ℝ≥0) / 4) ^ 5) =
          691 / 64 := by
        rw [show (1 : ℝ≥0) - 3 / 4 = 1 / 4 by
          apply NNReal.eq
          norm_num [NNReal.sub_def]]
        norm_num
      have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) heq
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv hn,
        ENNReal.coe_sub, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (64 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using hc

theorem square_meanMapCount_le (p : PMF α) :
    meanMapCount p 2 (by decide) ≤ (691 : ℝ≥0∞) / 64 :=
  (square_meanMapCount_le_capped_series p).trans square_capped_series_le

theorem square_meanMapCount_lt_eleven (p : PMF α) :
    meanMapCount p 2 (by decide) < 11 := by
  apply (square_meanMapCount_le p).trans_lt
  have h : (691 : ℝ≥0) / 64 < 11 := by norm_num
  have hc := ENNReal.coe_lt_coe.mpr h
  simpa only [ENNReal.coe_div (by norm_num : (64 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using hc

theorem square_oracle_meanMapCount_le (p : PMF α) :
    (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks 2 (by decide) ω)) ∂iidStream p) ≤
      (691 : ℝ≥0∞) / 64 := by
  rw [← meanMapCount_eq_decodedTime]
  exact square_meanMapCount_le p

end ProbabilityPowering

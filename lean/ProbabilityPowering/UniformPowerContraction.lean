import ProbabilityPowering.UniformPowerPairSurvival
import ProbabilityPowering.ImageIteration
import ProbabilityPowering.BackwardTail

set_option autoImplicit false

/-! # Exact-pair-rate contraction and later tails for general uniform powers -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

def uniformPowerImageBound (k : ℕ) : ℕ := k - 2 + k ^ k

local instance powerContractionFinsetMeasurable (n : ℕ) : MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem uniformPower_image_step_mean (n k : ℕ) (hk : 0 < k)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    (∫⁻ B, (((S.image B.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
      ∂(collisionBlockLaw (uniformSource n) k hk).toMeasure) ≤
        ENNReal.ofReal (uniformPowerPairSurvival n k hk) * ((S.card - 1 : ℕ) : ℝ≥0∞) :=
  blockImage_excess_mean_le (uniformSource n) hk _
    (fun a b hab => (uniformBlock_pair_separation_eq n k hk a b hab).le) S hS

theorem uniformPower_forwardImage_mean_step (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (m + 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw (uniformSource n) k hk)) ≤
        ENNReal.ofReal (uniformPowerPairSurvival n k hk) *
          ∫⁻ σ, (((forwardBlockImage σ m).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw (uniformSource n) k hk) := by
  let p := uniformSource n
  let r := collisionBlockLaw p k hk
  let μ := iidStream r
  let f := fun σ : ℕ → CollisionBlock (Fin (n + 1)) k => forwardBlockImage σ m
  let g := fun σ : ℕ → CollisionBlock (Fin (n + 1)) k => σ (m + 1)
  let v : Finset (Fin (n + 1)) × CollisionBlock (Fin (n + 1)) k → ℝ≥0∞ :=
    fun w => (((w.1.image w.2.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
  have hf : Measurable f := measurable_forwardBlockImage m
  have hg : Measurable g := measurable_pi_apply (m + 1)
  have hv : Measurable v := measurable_of_countable v
  have hmap : μ.map (fun σ => (f σ, g σ)) = (μ.map f).prod r.toMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp
      (forwardBlockImage_indep_next p hk m)]
    congr 1
    exact Measure.infinitePi_map_eval _ (m + 1)
  calc
    _ = ∫⁻ w, v w ∂(μ.map f).prod r.toMeasure := by
      rw [← hmap, lintegral_map hv (hf.prodMk hg)]
      apply lintegral_congr
      intro σ
      rw [forwardBlockImage_succ]
    _ = ∫⁻ σ, ∫⁻ B, v (f σ, B) ∂r.toMeasure ∂μ := by
      rw [lintegral_prod _ hv.aemeasurable, lintegral_map hv.lintegral_prod_right' hf]
    _ ≤ ∫⁻ σ, ENNReal.ofReal (uniformPowerPairSurvival n k hk) *
        (((forwardBlockImage σ m).card - 1 : ℕ) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro σ
      exact uniformPower_image_step_mean n k hk _ (forwardBlockImage_nonempty σ m)
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_forwardBlockImage_excess m)]

theorem uniformPower_forwardImage_geometric_mean (n k : ℕ) (hk : 2 ≤ k) (l : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (k - 1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw (uniformSource n) k (by omega))) ≤
        (uniformPowerImageBound k : ℝ≥0∞) *
          ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) ^ l := by
  induction l with
  | zero =>
    simpa only [uniformPowerImageBound, Nat.cast_add, Nat.cast_pow, Nat.add_zero,
      pow_zero, mul_one] using forwardBlockImage_collision_mean_le (uniformSource n) hk
  | succ l ih =>
    calc
      _ ≤ ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) *
          ∫⁻ σ, (((forwardBlockImage σ (k - 1 + l)).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw (uniformSource n) k (by omega)) := by
        simpa only [Nat.add_assoc] using uniformPower_forwardImage_mean_step n k (by omega) (k - 1 + l)
      _ ≤ ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) *
          ((uniformPowerImageBound k : ℝ≥0∞) *
            ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) ^ l) := mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ]; ring

theorem uniformPower_cftpTime_tail (n k : ℕ) (hk : 2 ≤ k) (l : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) k (by omega))
      {σ | (k + l : ℕ) < cftpTime σ} ≤ (uniformPowerImageBound k : ℝ≥0∞) *
        ENNReal.ofReal (uniformPowerPairSurvival n k (by omega)) ^ l := by
  rw [show k + l = (k - 1 + l) + 1 by omega, cftpTime_tail_eq_forwardImage]
  apply le_trans _ (uniformPower_forwardImage_geometric_mean n k hk l)
  apply meas_le_lintegral₀ (measurable_forwardBlockImage_excess (k - 1 + l)).aemeasurable
  intro σ hσ
  have hn : 1 ≤ (forwardBlockImage σ (k - 1 + l)).card - 1 := by
    change 1 < (forwardBlockImage σ (k - 1 + l)).card at hσ
    omega
  exact_mod_cast hn

end ProbabilityPowering

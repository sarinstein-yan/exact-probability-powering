import ProbabilityPowering.UniformExemptionBound
import ProbabilityPowering.SquareTail

set_option autoImplicit false

/-! # Uniform square contraction vanishes with the number of labels -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

local instance uniformTailFinsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

def uniformPairBound (n : ℕ) : ℝ := 4 / Real.sqrt ((n : ℝ) + 1)

theorem uniformPairBound_nonneg (n : ℕ) : 0 ≤ uniformPairBound n := by
  unfold uniformPairBound
  positivity

theorem tendsto_uniformPairBound : Tendsto uniformPairBound atTop (𝓝 0) :=
  tendsto_uniformSquare_argument 4

theorem uniform_pair_separation_probability_le (n : ℕ) {x z : Fin (n + 1)} (hxz : x ≠ z) :
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
      {B | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} ≤
        ENNReal.ofReal (uniformPairBound n) := by
  have he : {B : CollisionBlock (Fin (n + 1)) 2 | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} =
      {B | x ∈ B.toCollisionMap.exempt} ∪ {B | z ∈ B.toCollisionMap.exempt} := by
    ext B
    exact B.toCollisionMap.eval_ne_eval_iff hxz
  rw [he]
  calc
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1)) +
        ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1)) :=
      add_le_add (uniformBlock_exempt_probability_le n x) (uniformBlock_exempt_probability_le n z)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      unfold uniformPairBound
      ring

theorem uniform_forwardImage_mean_step (n m : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (m + 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))) ≤
        ENNReal.ofReal (uniformPairBound n) *
          ∫⁻ σ, (((forwardBlockImage σ m).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide)) := by
  let p := uniformSource n
  let r := collisionBlockLaw p 2 (by decide)
  let μ := iidStream r
  let f := fun σ : ℕ → CollisionBlock (Fin (n + 1)) 2 => forwardBlockImage σ m
  let g := fun σ : ℕ → CollisionBlock (Fin (n + 1)) 2 => σ (m + 1)
  let v : Finset (Fin (n + 1)) × CollisionBlock (Fin (n + 1)) 2 → ℝ≥0∞ :=
    fun w => (((w.1.image w.2.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
  have hf : Measurable f := measurable_forwardBlockImage m
  have hg : Measurable g := measurable_pi_apply (m + 1)
  have hv : Measurable v := measurable_of_countable v
  have hmap : μ.map (fun σ => (f σ, g σ)) = (μ.map f).prod r.toMeasure := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp
      (forwardBlockImage_indep_next p (by decide : 0 < 2) m)]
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
    _ ≤ ∫⁻ σ, ENNReal.ofReal (uniformPairBound n) *
        (((forwardBlockImage σ m).card - 1 : ℕ) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro σ
      exact blockImage_excess_mean_le p (by decide) _
        (fun _ _ hxz => uniform_pair_separation_probability_le n hxz)
        (forwardBlockImage σ m) (forwardBlockImage_nonempty σ m)
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_forwardBlockImage_excess m)]

theorem uniform_forwardImage_geometric_mean (n l : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))) ≤
        4 * ENNReal.ofReal (uniformPairBound n) ^ l := by
  induction l with
  | zero =>
    have h := forwardBlockImage_collision_mean_le (uniformSource n) (by decide : 2 ≤ 2)
    norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_self, zero_add,
      show 2 - 1 = 1 by decide, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_cast] at h
    simpa only [Nat.add_zero, pow_zero, mul_one] using h
  | succ l ih =>
    calc
      _ ≤ ENNReal.ofReal (uniformPairBound n) *
          ∫⁻ σ, (((forwardBlockImage σ (1 + l)).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide)) := by
        simpa only [Nat.add_assoc] using uniform_forwardImage_mean_step n (1 + l)
      _ ≤ ENNReal.ofReal (uniformPairBound n) * (4 * ENNReal.ofReal (uniformPairBound n) ^ l) :=
        mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ]; ring

theorem uniform_cftpTime_tail (n l : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))
      {σ | (2 + l : ℕ) < cftpTime σ} ≤ 4 * ENNReal.ofReal (uniformPairBound n) ^ l := by
  rw [show 2 + l = (1 + l) + 1 by omega, cftpTime_tail_eq_forwardImage]
  apply le_trans _ (uniform_forwardImage_geometric_mean n l)
  apply meas_le_lintegral₀ (measurable_forwardBlockImage_excess (1 + l)).aemeasurable
  intro σ hσ
  have hn : 1 ≤ (forwardBlockImage σ (1 + l)).card - 1 := by
    change 1 < (forwardBlockImage σ (1 + l)).card at hσ
    omega
  exact_mod_cast hn

end ProbabilityPowering

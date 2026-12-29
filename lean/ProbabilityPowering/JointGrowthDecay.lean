import ProbabilityPowering.JointGrowthPopulation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-! # Exponential-scale negligibility of the joint-growth error terms -/

noncomputable section
namespace ProbabilityPowering
open Filter
open scoped Topology Classical

theorem tendsto_superexponential_scaled (β C d : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    Tendsto (fun k : ℕ => Real.exp (d * (k : ℝ)) *
      Real.exp (-(Real.exp (β * (k : ℝ)) / (C * (k : ℝ))))) atTop (𝓝 0) := by
  have hd : Tendsto (fun k : ℕ => Real.exp (β * (k : ℝ)) / (k : ℝ) ^ 2) atTop atTop := by
    simpa using (tendsto_exp_mul_div_rpow_atTop 2 β hβ).comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ k : ℕ in atTop, Real.exp (d * (k : ℝ)) *
      Real.exp (-(Real.exp (β * (k : ℝ)) / (C * (k : ℝ)))) ≤ Real.exp (-(k : ℝ)) := by
    filter_upwards [hd.eventually (eventually_ge_atTop (C * (d + 1))), eventually_gt_atTop 0] with k hk hk0
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hm : C * (d + 1) * (k : ℝ) ^ 2 ≤ Real.exp (β * (k : ℝ)) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)).mp hk
    have hb : (d + 1) * (k : ℝ) ≤ Real.exp (β * (k : ℝ)) / (C * (k : ℝ)) := by
      apply (le_div_iff₀ (mul_pos hC hkR)).mpr
      convert hm using 1
      ring
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  apply squeeze_zero' (Eventually.of_forall (fun k => by positivity)) he
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem tendsto_jointGrowth_middle_scaled (d : ℝ) :
    Tendsto (fun k : ℕ => Real.exp (d * (k : ℝ)) *
      collisionPhi k (jointGrowthA * (k : ℝ)) ^ (jointGrowthPopulation k - 2)) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 4] with k hk
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (collisionPhi_pos k (by omega)
        (mul_nonneg (by norm_num [jointGrowthA]) (Nat.cast_nonneg k))).le _)
  · filter_upwards [eventually_ge_atTop 4] with k hk
    exact mul_le_mul_of_nonneg_left (jointGrowth_middle_bound k hk) (Real.exp_pos _).le
  · exact tendsto_superexponential_scaled jointGrowthBeta (2 * Real.exp 1) d
      jointGrowthBeta_pos (by positivity)

theorem tendsto_jointGrowth_last_scaled :
    Tendsto (fun k : ℕ => Real.exp (jointGrowthGamma * (k : ℝ)) *
      (((jointGrowthPopulation k - 2 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k)) atTop (𝓝 0) := by
  have hb : ∀ k : ℕ, Real.exp (jointGrowthGamma * (k : ℝ)) *
      (((jointGrowthPopulation k - 2 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k) ≤
      Real.exp (-((jointGrowthEta - jointGrowthGamma) * (k : ℝ))) := by
    intro k
    have h := mul_le_mul_of_nonneg_left (jointGrowth_last_bound k)
      (Real.exp_pos (jointGrowthGamma * (k : ℝ))).le
    rw [← Real.exp_add] at h
    convert h using 1
    congr 1
    ring
  apply squeeze_zero (fun k => by positivity) hb
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr jointGrowthEta_gt_gamma))

def jointGrowthAnalyticUpper (k : ℕ) : ℝ :=
  2 * Real.exp (-(jointGrowthGamma * (k : ℝ))) +
    2 * (1 / 2 : ℝ) ^ k * collisionPhi k (jointGrowthA * (k : ℝ)) ^ (jointGrowthPopulation k - 2) +
    ((jointGrowthPopulation k - 2 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k

theorem tendsto_jointGrowthAnalyticUpper_scaled :
    Tendsto (fun k : ℕ => Real.exp (jointGrowthGamma * (k : ℝ)) * jointGrowthAnalyticUpper k)
      atTop (𝓝 2) := by
  have hm : Tendsto (fun k : ℕ => Real.exp (jointGrowthGamma * (k : ℝ)) *
      (2 * (1 / 2 : ℝ) ^ k * collisionPhi k (jointGrowthA * (k : ℝ)) ^ (jointGrowthPopulation k - 2)))
        atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 4] with k hk
      have hp : 0 ≤ collisionPhi k (jointGrowthA * (k : ℝ)) := (collisionPhi_pos k (by omega)
        (mul_nonneg (by norm_num [jointGrowthA]) (Nat.cast_nonneg k))).le
      positivity
    · filter_upwards [eventually_ge_atTop 4] with k hk
      have hp : 0 ≤ collisionPhi k (jointGrowthA * (k : ℝ)) := (collisionPhi_pos k (by omega)
        (mul_nonneg (by norm_num [jointGrowthA]) (Nat.cast_nonneg k))).le
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ 2 * Real.exp (jointGrowthGamma * (k : ℝ)) *
          collisionPhi k (jointGrowthA * (k : ℝ)) ^ (jointGrowthPopulation k - 2) by positivity)
      convert hmul using 1
      ring
    · simpa only [mul_zero, mul_one, mul_assoc] using
        (tendsto_jointGrowth_middle_scaled jointGrowthGamma).const_mul 2
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).add hm).add tendsto_jointGrowth_last_scaled
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with k
  have he : Real.exp (jointGrowthGamma * (k : ℝ)) *
      Real.exp (-(jointGrowthGamma * (k : ℝ))) = 1 := by rw [← Real.exp_add]; simp
  dsimp [jointGrowthAnalyticUpper]
  nlinarith [he]

theorem jointGrowthAnalyticUpper_pos (k : ℕ) : 0 < jointGrowthAnalyticUpper k := by
  have hp : 0 ≤ collisionPhi k (jointGrowthA * (k : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le
      (expPartial_nonneg k (mul_nonneg (by norm_num [jointGrowthA]) (Nat.cast_nonneg k)))
  unfold jointGrowthAnalyticUpper
  positivity

theorem jointGrowthBase_pow (k : ℕ) : jointGrowthBase ^ k = Real.exp (jointGrowthGamma * (k : ℝ)) := by
  rw [jointGrowthBase_eq_exp, ← Real.exp_nat_mul, mul_comm]

theorem tendsto_jointGrowthAnalyticUpper_base_scaled :
    Tendsto (fun k : ℕ => jointGrowthBase ^ k * jointGrowthAnalyticUpper k) atTop (𝓝 2) := by
  simpa only [jointGrowthBase_pow] using tendsto_jointGrowthAnalyticUpper_scaled

theorem tendsto_jointGrowthAnalyticUpper_reciprocal_scaled :
    Tendsto (fun k : ℕ => 1 / (jointGrowthBase ^ k * jointGrowthAnalyticUpper k))
      atTop (𝓝 (1 / 2 : ℝ)) :=
  tendsto_const_nhds.div tendsto_jointGrowthAnalyticUpper_base_scaled (by norm_num)

end ProbabilityPowering

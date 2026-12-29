import ProbabilityPowering.UniformPairIntegral
import ProbabilityPowering.PoissonArrivals
import ProbabilityPowering.JointGrowthPopulation

set_option autoImplicit false

/-! # Finite cutoff bound for the actual pair-merger probability -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

def erlangLaplaceKernel (j : ℕ) (r t : ℝ) : ℝ :=
  Real.exp (-(r * t)) * t ^ j / (j.factorial : ℝ)

theorem erlangLaplaceKernel_nonneg (j : ℕ) (r t : ℝ) (ht : 0 ≤ t) :
    0 ≤ erlangLaplaceKernel j r t := by
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht j)) (by positivity)

theorem erlangLaplaceKernel_continuous (j : ℕ) (r : ℝ) :
    Continuous (erlangLaplaceKernel j r) := by
  unfold erlangLaplaceKernel
  fun_prop

theorem integrableOn_erlangLaplaceKernel (j : ℕ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (erlangLaplaceKernel j r) (Ioi 0) := by
  have he : erlangLaplaceKernel j r = fun t =>
      (j.factorial : ℝ)⁻¹ * (t ^ j * Real.exp (-(r * t))) := by
    funext t
    unfold erlangLaplaceKernel
    ring
  rw [he]
  exact (integrableOn_exp_monomial j r hr).const_mul _

theorem integral_erlangLaplaceKernel (j : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, erlangLaplaceKernel j r t) = (1 / r) ^ (j + 1) := by
  have he : erlangLaplaceKernel j r = fun t =>
      (j.factorial : ℝ)⁻¹ * (t ^ j * Real.exp (-(r * t))) := by
    funext t
    unfold erlangLaplaceKernel
    ring
  rw [he, integral_const_mul, integral_pow_mul_exp j hr]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem integral_erlangLaplaceKernel_Ioc (j : ℕ) (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ t : ℝ in Ioc 0 c, erlangLaplaceKernel j r t) =
      (1 / r) ^ (j + 1) * (erlangMeasure j).real (Iic (r * c)) := by
  have he : erlangLaplaceKernel j r = fun t => r⁻¹ ^ j *
      (Real.exp (-(r * t)) * (r * t) ^ j / (j.factorial : ℝ)) := by
    funext t
    unfold erlangLaplaceKernel
    rw [mul_pow, inv_pow]
    have hp : r ^ j ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => Real.exp (-x) * x ^ j / (j.factorial : ℝ)) hr.ne', mul_zero, smul_eq_mul,
    intervalIntegral.integral_of_le (mul_nonneg hr.le hc),
    ← integral_Icc_eq_integral_Ioc, integral_erlangTerm_Icc j (mul_nonneg hr.le hc),
    Measure.real, erlangMeasure_Iic j (mul_nonneg hr.le hc),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (collisionPhi_le_one _ (mul_nonneg hr.le hc))),
    one_div, pow_succ]
  ring

theorem collisionPhi_antitone_nonneg (k : ℕ) (hk : 0 < k) :
    AntitoneOn (collisionPhi k) (Ici 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  intro x hx y hy hxy
  have hm := measure_mono (μ := erlangMeasure j) (Ioi_subset_Ioi hxy)
  rw [erlangMeasure_Ioi j hx, erlangMeasure_Ioi j hy] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (collisionPhi_pos _ (by omega) hx).le).mp hm

theorem integrableOn_erlangLaplaceKernel_phi (j k m : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => erlangLaplaceKernel j r t * collisionPhi k t ^ m) (Ioi 0) := by
  apply (integrableOn_erlangLaplaceKernel j r hr).mono'
    ((by unfold erlangLaplaceKernel collisionPhi expPartial; fun_prop :
      Continuous (fun t => erlangLaplaceKernel j r t * collisionPhi k t ^ m)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (erlangLaplaceKernel_nonneg j r t ht.le)
    (pow_nonneg (collisionPhi_pos k hk ht.le).le m))]
  exact mul_le_of_le_one_right (erlangLaplaceKernel_nonneg j r t ht.le)
    (pow_le_one₀ (collisionPhi_pos k hk ht.le).le (collisionPhi_le_one k ht.le))

theorem integral_erlangLaplaceKernel_phi_le (j k m : ℕ) (hk : 0 < k)
    (r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, erlangLaplaceKernel j r t * collisionPhi k t ^ m) ≤
      (1 / r) ^ (j + 1) := by
  rw [← integral_erlangLaplaceKernel j r hr]
  apply setIntegral_mono_on (integrableOn_erlangLaplaceKernel_phi j k m hk r hr)
    (integrableOn_erlangLaplaceKernel j r hr) measurableSet_Ioi
  intro t ht
  exact mul_le_of_le_one_right (erlangLaplaceKernel_nonneg j r t ht.le)
    (pow_le_one₀ (collisionPhi_pos k hk ht.le).le (collisionPhi_le_one k ht.le))

theorem integral_erlangLaplaceKernel_phi_cutoff (j k m : ℕ) (hk : 0 < k)
    (r c : ℝ) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ t : ℝ in Ioi 0, erlangLaplaceKernel j r t * collisionPhi k t ^ m) ≤
      (1 / r) ^ (j + 1) * (erlangMeasure j).real (Iic (r * c)) +
        collisionPhi k c ^ m * (1 / r) ^ (j + 1) := by
  let h := erlangLaplaceKernel j r
  have hi : IntegrableOn h (Ioi 0) := integrableOn_erlangLaplaceKernel j r hr
  have hcut : IntegrableOn ((Iic c).indicator h) (Ioi 0) :=
    hi.indicator measurableSet_Iic
  have hb : (∫ t : ℝ in Ioi 0, h t * collisionPhi k t ^ m) ≤
      ∫ t : ℝ in Ioi 0, (Iic c).indicator h t + collisionPhi k c ^ m * h t := by
    apply setIntegral_mono_on (integrableOn_erlangLaplaceKernel_phi j k m hk r hr)
      (hcut.add (hi.const_mul _)) measurableSet_Ioi
    intro t ht
    simp only [Pi.add_apply]
    have ht0 := erlangLaplaceKernel_nonneg j r t ht.le
    have hcp : 0 ≤ collisionPhi k c ^ m := pow_nonneg (collisionPhi_pos k hk hc).le m
    by_cases htc : t ≤ c
    · rw [Set.indicator_of_mem (show t ∈ Iic c from htc)]
      have hle := mul_le_of_le_one_right ht0
        (pow_le_one₀ (collisionPhi_pos k hk ht.le).le (collisionPhi_le_one k ht.le) (n := m))
      exact hle.trans (le_add_of_nonneg_right (mul_nonneg hcp ht0))
    · rw [Set.indicator_of_notMem (show t ∉ Iic c from htc), zero_add]
      have hp := pow_le_pow_left₀ (collisionPhi_pos k hk ht.le).le
        (collisionPhi_antitone_nonneg k hk (show c ∈ Ici (0 : ℝ) from hc)
          (show t ∈ Ici (0 : ℝ) from (le_of_lt ht : (0 : ℝ) ≤ t))
          (le_of_lt (lt_of_not_ge htc))) m
      exact (mul_le_mul_of_nonneg_left hp ht0).trans_eq (mul_comm _ _)
  rw [integral_add hcut (hi.const_mul _), integral_const_mul,
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm (Iic c) (Ioi 0), Ioi_inter_Iic] at hb
  simpa only [h, integral_erlangLaplaceKernel_Ioc j r c hr hc,
    integral_erlangLaplaceKernel j r hr] using hb

theorem erlangLaplaceKernel_extra (j : ℕ) (r t : ℝ) :
    Real.exp (-t) * t ^ j / (j.factorial : ℝ) * Real.exp (-(r * t)) =
      erlangLaplaceKernel j (1 + r) t := by
  unfold erlangLaplaceKernel
  have he : Real.exp (-t) * Real.exp (-(r * t)) = Real.exp (-((1 + r) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-t) * Real.exp (-(r * t))) * (t ^ j / (j.factorial : ℝ)) := by ring
    _ = _ := by rw [he]; ring

theorem uniformPowerPairMerger_kernel_integral (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    uniformPowerPairMerger n k hk =
      2 * (∫ t : ℝ in Ioi 0, erlangLaplaceKernel (k - 1) 2 t * collisionPhi k t ^ (n - 1)) +
      ((n - 1 : ℕ) : ℝ) *
        (∫ t : ℝ in Ioi 0, erlangLaplaceKernel (k - 1) 3 t * collisionPhi k t ^ (n - 2)) := by
  rw [uniformPowerPairMerger_integral n k hn hk]
  have htwo (t : ℝ) : Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-t) = erlangLaplaceKernel (k - 1) 2 t := by
    simpa only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using
      erlangLaplaceKernel_extra (k - 1) 1 t
  have hthree (t : ℝ) : Real.exp (-t) * t ^ (k - 1) / ((k - 1).factorial : ℝ) *
      Real.exp (-(2 * t)) = erlangLaplaceKernel (k - 1) 3 t := by
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      erlangLaplaceKernel_extra (k - 1) 2 t
  simp_rw [htwo, hthree]

theorem uniformPowerPairMerger_cutoff (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (c : ℝ) (hc : 0 ≤ c) :
    uniformPowerPairMerger n k hk ≤
      2 * (1 / 2 : ℝ) ^ k * (gammaMeasure (k : ℝ) 1).real (Iic (2 * c)) +
      2 * (1 / 2 : ℝ) ^ k * collisionPhi k c ^ (n - 1) +
      ((n - 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k := by
  have hfirst := integral_erlangLaplaceKernel_phi_cutoff (k - 1) k (n - 1) hk 2 c
    (by norm_num) hc
  have hlast := integral_erlangLaplaceKernel_phi_le (k - 1) k (n - 2) hk 3 (by norm_num)
  have hgamma : erlangMeasure (k - 1) = gammaMeasure (k : ℝ) 1 := by
    rw [erlangMeasure_eq_gamma]
    congr 1
    exact_mod_cast Nat.sub_add_cancel hk
  rw [Nat.sub_add_cancel hk, hgamma] at hfirst
  rw [Nat.sub_add_cancel hk] at hlast
  rw [uniformPowerPairMerger_kernel_integral n k hn hk]
  have h := add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hlast (Nat.cast_nonneg (n - 1)))
  convert h using 1
  ring

end ProbabilityPowering

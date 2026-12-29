import ProbabilityPowering.UniformCollisionLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.PiSystem

set_option autoImplicit false

/-! # Weak convergence of the original uniform collision laws to Rayleigh -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical

/-- Survival probabilities at all real thresholds determine weak convergence. -/
theorem probabilityMeasure_tendsto_of_Ioi {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ t : ℝ, Tendsto (fun n => (μ n : Measure ℝ).real (Ioi t)) atTop
      (𝓝 ((ν : Measure ℝ).real (Ioi t)))) : Tendsto μ atTop (𝓝 ν) := by
  apply (isPiSystem_Ioc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro s ⟨a, b, hab, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
    refine ⟨Ioc (x - ε / 2) (x + ε / 2), ⟨x - ε / 2, x + ε / 2, by dsimp; linarith, rfl⟩,
      Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
    intro y hy
    apply hball
    change dist y x < ε
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rintro s ⟨a, b, hab, rfl⟩
    change a < b at hab
    have he (ρ : ProbabilityMeasure ℝ) :
        (ρ : Measure ℝ).real (Ioc a b) =
          (ρ : Measure ℝ).real (Ioi a) - (ρ : Measure ℝ).real (Ioi b) := by
      rw [← Ioi_diff_Ioi]
      exact measureReal_diff (μ := (ρ : Measure ℝ)) (Ioi_subset_Ioi hab.le) measurableSet_Ioi
    have hi : Tendsto (fun n => (μ n : Measure ℝ).real (Ioc a b)) atTop
        (𝓝 ((ν : Measure ℝ).real (Ioc a b))) := by
      simpa only [he] using (h a).sub (h b)
    apply NNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using hi

/-- A Rayleigh random variable is sqrt(2E), where E is rate-one exponential. -/
def rayleighLaw : ProbabilityMeasure ℝ :=
  ⟨(expMeasure 1).map (fun x : ℝ => Real.sqrt (2 * x)),
    Measure.isProbabilityMeasure_map (by fun_prop)⟩

theorem rayleighLaw_Ioi {t : ℝ} (ht : 0 ≤ t) :
    (rayleighLaw : Measure ℝ) (Ioi t) = ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  change ((expMeasure 1).map (fun x : ℝ => Real.sqrt (2 * x))) (Ioi t) = _
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have he : (fun x : ℝ => Real.sqrt (2 * x)) ⁻¹' Ioi t = Ioi (t ^ 2 / 2) := by
    ext x
    change (t < Real.sqrt (2 * x)) ↔ t ^ 2 / 2 < x
    rw [Real.lt_sqrt ht]
    constructor <;> intro h <;> linarith
  rw [he, unitExp_Ioi (by positivity)]

theorem rayleighLaw_real_Ioi {t : ℝ} (ht : 0 ≤ t) :
    (rayleighLaw : Measure ℝ).real (Ioi t) = Real.exp (-(t ^ 2 / 2)) := by
  rw [measureReal_def, rayleighLaw_Ioi ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem rayleighLaw_real_Ioi_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    (rayleighLaw : Measure ℝ).real (Ioi t) = 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [rayleighLaw_real_Ioi (le_refl 0)]
    norm_num
  · have he : (fun x : ℝ => Real.sqrt (2 * x)) ⁻¹' Ioi t = univ := by
      apply eq_univ_of_forall
      intro x
      exact lt_of_lt_of_le ht (Real.sqrt_nonneg _)
    change (((expMeasure 1).map (fun x : ℝ => Real.sqrt (2 * x))) (Ioi t)).toReal = _
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, he, measure_univ, ENNReal.toReal_one]

/-- The law of the existing normalized inclusive oracle collision index. -/
def uniformCollisionLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(iidStream (uniformSource n)).map (uniformCollisionIndex n),
    Measure.isProbabilityMeasure_map (measurable_uniformCollisionIndex n).aemeasurable⟩

theorem uniformCollisionLaw_real_Ioi (n : ℕ) (t : ℝ) :
    (uniformCollisionLaw n : Measure ℝ).real (Ioi t) = uniformCollisionSurvival n t := by
  change (((iidStream (uniformSource n)).map (uniformCollisionIndex n)) (Ioi t)).toReal = _
  rw [Measure.map_apply (measurable_uniformCollisionIndex n) measurableSet_Ioi]
  rfl

/-- Weak convergence in Mathlib's probability-measure topology. -/
theorem tendsto_uniformCollisionLaw : Tendsto uniformCollisionLaw atTop (𝓝 rayleighLaw) := by
  apply probabilityMeasure_tendsto_of_Ioi
  intro t
  by_cases ht : t ≤ 0
  · simpa only [uniformCollisionLaw_real_Ioi, uniformCollisionSurvival_of_nonpos _ ht,
      rayleighLaw_real_Ioi_of_nonpos ht] using
        (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  · have ht' : 0 ≤ t := (lt_of_not_ge ht).le
    simpa only [uniformCollisionLaw_real_Ioi, rayleighLaw_real_Ioi ht'] using
      tendsto_uniformCollisionSurvival ht'

end ProbabilityPowering

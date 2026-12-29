import ProbabilityPowering.ScaledFactorialLimit
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option autoImplicit false

/-! # Conditional Poisson zero mass from finite Bonferroni bounds

This proves the zero-mass limit along deterministic positive size ratios.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

def poissonBonferroniSum (rate : ℝ) (t : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (rate ^ r / (r.factorial : ℝ))

theorem tendsto_intersectionBinomialMoment (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i)))
    (r : ℕ) : Tendsto (fun n => intersectionBinomialMoment (n + 1) (d n) r) atTop
      (𝓝 ((∏ i, x i) ^ r / (r.factorial : ℝ))) := by
  have h := (tendsto_critical_intersection_factorial k hk d x hx hd r).div_const
    (r.factorial : ℝ)
  apply h.congr'
  filter_upwards [eventually_ge_atTop r] with n hn
  have he := factorial_choose_product_identity (by omega : 0 < k) (n + 1) r
    (by omega) (d n)
  rw [← he, mul_assoc]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast r.factorial_ne_zero)

theorem tendsto_intersectionBonferroniSum (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i)))
    (t : ℕ) : Tendsto (fun n => intersectionBonferroniSum (n + 1) (d n) t) atTop
      (𝓝 (poissonBonferroniSum (∏ i, x i) t)) := by
  exact tendsto_finset_sum _ (fun r _ =>
    (tendsto_intersectionBinomialMoment k hk d x hx hd r).const_mul ((-1 : ℝ) ^ r))

theorem tendsto_poissonBonferroniSum (rate : ℝ) :
    Tendsto (poissonBonferroniSum rate) atTop (𝓝 (Real.exp (-rate))) := by
  have hs : HasSum (fun r : ℕ => (-1 : ℝ) ^ r * (rate ^ r / (r.factorial : ℝ)))
      (Real.exp (-rate)) := by
    rw [Real.exp_eq_exp_ℝ]
    have h := NormedSpace.expSeries_div_hasSum_exp (-rate)
    have he : (fun r : ℕ => (-rate) ^ r / (r.factorial : ℝ)) =
        (fun r : ℕ => (-1 : ℝ) ^ r * (rate ^ r / (r.factorial : ℝ))) := by
      funext r
      rw [neg_pow rate r, mul_div_assoc]
    rw [he] at h
    exact h
  have ht : Tendsto (fun t : ℕ => t + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun t ht => by omega⟩
  exact hs.tendsto_sum_nat.comp ht

theorem tendsto_of_bonferroni_sandwich
    (a : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (A : ℕ → ℝ) (l : ℝ)
    (ha : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (A t)))
    (hA : Tendsto A atTop (𝓝 l))
    (hb : ∀ t, ∀ᶠ n in atTop, a n (2 * t + 1) ≤ q n ∧ q n ≤ a n (2 * t)) :
    Tendsto q atTop (𝓝 l) := by
  have hodd : Tendsto (fun t : ℕ => 2 * t + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun t ht => by omega⟩
  have heven : Tendsto (fun t : ℕ => 2 * t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b, fun t ht => by omega⟩
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨t, ht⟩ := ((hA.comp hodd).eventually (lt_mem_nhds hc)).exists
    filter_upwards [(ha (2 * t + 1)).eventually (lt_mem_nhds ht), hb t] with n hn hb'
    exact hn.trans_le hb'.1
  · intro c hc
    obtain ⟨t, ht⟩ := ((hA.comp heven).eventually (gt_mem_nhds hc)).exists
    filter_upwards [(ha (2 * t)).eventually (gt_mem_nhds ht), hb t] with n hn hb'
    exact hb'.2.trans_lt hn

local instance poissonZeroMeasurableSpace (n : ℕ) : MeasurableSpace (Finset (Fin (n + 1))) := ⊤

def conditionalIntersectionZero {k : ℕ} (n : ℕ)
    (p : Fin k → PMF (Finset (Fin (n + 1)))) (d : Fin k → ℕ) : ℝ :=
  (independentSubsetVectorMeasure p).real
    {s | (∀ i, (s i).card = d i) ∧ (subsetVectorIntersection s).card = 0} /
    (independentSubsetVectorMeasure p).real {s | ∀ i, (s i).card = d i}

theorem tendsto_conditionalIntersectionZero (k : ℕ) (hk : 2 ≤ k)
    (p : (n : ℕ) → Fin k → PMF (Finset (Fin (n + 1))))
    (hp : ∀ n i, SubsetExchangeable (p n i))
    (d : ℕ → Fin k → ℕ) (hsize : ∀ n i, d n i ≤ n + 1)
    (hpos : ∀ᶠ n in atTop,
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i))) :
    Tendsto (fun n => conditionalIntersectionZero n (p n) (d n)) atTop
      (𝓝 (Real.exp (-(∏ i, x i)))) := by
  apply tendsto_of_bonferroni_sandwich
    (fun n t => intersectionBonferroniSum (n + 1) (d n) t)
    (fun n => conditionalIntersectionZero n (p n) (d n))
    (poissonBonferroniSum (∏ i, x i)) _
    (tendsto_intersectionBonferroniSum k hk d x hx hd)
    (tendsto_poissonBonferroniSum (∏ i, x i))
  intro t
  filter_upwards [hpos] with n hn
  simpa only [Fintype.card_fin] using
    independentSubsetVector_conditional_zero_bonferroni (p n) (hp n) (d n)
      (fun i => by simpa only [Fintype.card_fin] using hsize n i) hn t

end ProbabilityPowering

import ProbabilityPowering.IntersectionPoissonMass

set_option autoImplicit false

/-! # Conditional mass limits along arbitrary diverging populations

The population index may be any sequence tending to infinity. This is
needed for a compactness argument proving uniformity, rather than merely
pointwise convergence along a single prescribed size sequence.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem tendsto_intersectionBinomialMoment_along (k : ℕ) (hk : 2 ≤ k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (d : ℕ → Fin k → ℕ)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale (N n) k) atTop (𝓝 (x i)))
    (r : ℕ) : Tendsto (fun n => intersectionBinomialMoment (N n + 1) (d n) r) atTop
      (𝓝 ((∏ i, x i) ^ r / (r.factorial : ℝ))) := by
  have hp := tendsto_finset_prod (Finset.univ : Finset (Fin k)) (fun i _ =>
    tendsto_scaled_descFactorial (fun n => d n i) (fun n => uniformPowerScale (N n) k)
      (fun n => uniformPowerScale_pos (N n) k) ((tendsto_uniformPowerScale k hk).comp hN)
      (x i) (hx i) (hd i) r)
  have hl := hp.div (((tendsto_population_descFactorial r).comp hN).pow (k - 1)) (by simp)
  simp only [one_pow, div_one, Finset.prod_pow] at hl
  have hf : Tendsto (fun n => (∏ i, (Nat.descFactorial (d n i) r : ℝ)) /
      (Nat.descFactorial (N n + 1) r : ℝ) ^ (k - 1)) atTop (𝓝 ((∏ i, x i) ^ r)) := by
    apply hl.congr'
    filter_upwards [hN.eventually_ge_atTop r] with n hn
    exact (critical_factorial_ratio_normalized (N n) k r (by omega) (by omega) (d n)).symm
  apply (hf.div_const (r.factorial : ℝ)).congr'
  filter_upwards [hN.eventually_ge_atTop r] with n hn
  have he := factorial_choose_product_identity (by omega : 0 < k) (N n + 1) r
    (by omega) (d n)
  rw [← he, mul_assoc]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast r.factorial_ne_zero)

theorem tendsto_intersectionPointBonferroniSum_along (k : ℕ) (hk : 2 ≤ k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (d : ℕ → Fin k → ℕ)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale (N n) k) atTop (𝓝 (x i)))
    (j t : ℕ) : Tendsto (fun n => intersectionPointBonferroniSum (N n + 1) (d n) j t) atTop
      (𝓝 (((∏ i, x i) ^ j / (j.factorial : ℝ)) * poissonBonferroniSum (∏ i, x i) t)) := by
  have h := tendsto_finset_sum (Finset.range (t + 1)) (fun r _ =>
    (tendsto_intersectionBinomialMoment_along k hk N hN d x hx hd (j + r)).const_mul
      ((-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ)))
  have he : (∑ r ∈ Finset.range (t + 1), (-1 : ℝ) ^ r * (Nat.choose (j + r) j : ℝ) *
      ((∏ i, x i) ^ (j + r) / ((j + r).factorial : ℝ))) =
      ((∏ i, x i) ^ j / (j.factorial : ℝ)) * poissonBonferroniSum (∏ i, x i) t := by
    unfold poissonBonferroniSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_assoc, shifted_poisson_coefficient]
    ring
  rw [he] at h
  exact h

local instance intersectionSubsequenceMeasurableSpace (n : ℕ) :
    MeasurableSpace (Finset (Fin (n + 1))) := ⊤

theorem tendsto_conditionalIntersectionPoint_along (k : ℕ) (hk : 2 ≤ k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (p : (n : ℕ) → Fin k → PMF (Finset (Fin (N n + 1))))
    (hp : ∀ n i, SubsetExchangeable (p n i))
    (d : ℕ → Fin k → ℕ) (hsize : ∀ᶠ n in atTop, ∀ i, d n i ≤ N n + 1)
    (hpos : ∀ᶠ n in atTop,
      independentSubsetVectorMeasure (p n) {s | ∀ i, (s i).card = d n i} ≠ 0)
    (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale (N n) k) atTop (𝓝 (x i)))
    (j : ℕ) : Tendsto (fun n => conditionalIntersectionPoint (N n) (p n) (d n) j) atTop
      (𝓝 (Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ))) := by
  have hlim := (tendsto_poissonBonferroniSum (∏ i, x i)).const_mul
    ((∏ i, x i) ^ j / (j.factorial : ℝ))
  have he : ((∏ i, x i) ^ j / (j.factorial : ℝ)) * Real.exp (-(∏ i, x i)) =
      Real.exp (-(∏ i, x i)) * (∏ i, x i) ^ j / (j.factorial : ℝ) := by ring
  rw [he] at hlim
  apply tendsto_of_bonferroni_sandwich
    (fun n t => intersectionPointBonferroniSum (N n + 1) (d n) j t)
    (fun n => conditionalIntersectionPoint (N n) (p n) (d n) j)
    (fun t => ((∏ i, x i) ^ j / (j.factorial : ℝ)) * poissonBonferroniSum (∏ i, x i) t) _
    (tendsto_intersectionPointBonferroniSum_along k hk N hN d x hx hd j) hlim
  intro t
  filter_upwards [hsize, hpos] with n hn hn'
  simpa only [Fintype.card_fin] using
    independentSubsetVector_conditional_point_bonferroni (p n) (hp n) (d n)
      (fun i => by simpa only [Fintype.card_fin] using hn i) hn' j t

end ProbabilityPowering

import ProbabilityPowering.SubsetBonferroni
import Mathlib.Data.Nat.Factorial.BigOperators

set_option autoImplicit false

/-! # Fixed-order factorial asymptotics at the collision scale -/

noncomputable section
namespace ProbabilityPowering
open Filter
open scoped Topology Classical

theorem tendsto_nat_of_scaled_positive (d : ℕ → ℕ) (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hbTop : Tendsto b atTop atTop)
    (x : ℝ) (hx : 0 < x) (hd : Tendsto (fun n => (d n : ℝ) / b n) atTop (𝓝 x)) :
    Tendsto (fun n => (d n : ℝ)) atTop atTop := by
  have h := hbTop.atTop_mul_pos hx hd
  simpa only [mul_div_cancel₀ _ (hb _).ne'] using h

theorem tendsto_scaled_descFactorial (d : ℕ → ℕ) (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hbTop : Tendsto b atTop atTop)
    (x : ℝ) (hx : 0 < x) (hd : Tendsto (fun n => (d n : ℝ) / b n) atTop (𝓝 x))
    (r : ℕ) : Tendsto (fun n => (Nat.descFactorial (d n) r : ℝ) / b n ^ r)
      atTop (𝓝 (x ^ r)) := by
  have hdt := tendsto_nat_of_scaled_positive d b hb hbTop x hx hd
  have hshift (j : ℕ) : Tendsto (fun n => ((d n : ℝ) - j) / b n) atTop (𝓝 x) := by
    simpa only [sub_div, sub_zero] using hd.sub (hbTop.const_div_atTop (j : ℝ))
  have hp := tendsto_finset_prod (Finset.range r) (fun j _ => hshift j)
  simp only [Finset.prod_const, Finset.card_range] at hp
  apply hp.congr'
  filter_upwards [hdt.eventually_ge_atTop (r : ℝ)] with n hn
  have hrn : r ≤ d n := by exact_mod_cast hn
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hden : b n ^ r = ∏ _j ∈ Finset.range r, b n := by simp
  rw [hden, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega : j ≤ d n)]

theorem tendsto_population_descFactorial (r : ℕ) :
    Tendsto (fun n : ℕ => (Nat.descFactorial (n + 1) r : ℝ) / ((n : ℝ) + 1) ^ r)
      atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have h := tendsto_scaled_descFactorial (fun n => n + 1) (fun n => (n : ℝ) + 1)
    (fun _ => by positivity) hn 1 (by norm_num)
    (by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)) using 1
      funext n
      simp only [Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)) r
  simpa only [one_pow] using h

theorem uniformPowerScale_pow (n k : ℕ) (hk : 0 < k) :
    uniformPowerScale n k ^ k = ((n : ℝ) + 1) ^ (k - 1) := by
  rw [uniformPowerScale_eq_div, div_pow, uniformPowerRoot_pow n k hk]
  have he : ((n : ℝ) + 1) ^ k = ((n : ℝ) + 1) ^ (k - 1) * ((n : ℝ) + 1) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [he, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

theorem critical_factorial_ratio_normalized (n k r : ℕ) (hk : 0 < k)
    (hr : r ≤ n + 1) (d : Fin k → ℕ) :
    (∏ i, (Nat.descFactorial (d i) r : ℝ)) /
      (Nat.descFactorial (n + 1) r : ℝ) ^ (k - 1) =
    (∏ i, ((Nat.descFactorial (d i) r : ℝ) / uniformPowerScale n k ^ r)) /
      ((Nat.descFactorial (n + 1) r : ℝ) / ((n : ℝ) + 1) ^ r) ^ (k - 1) := by
  have hdf : (Nat.descFactorial (n + 1) r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hr).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hscale : (uniformPowerScale n k ^ r) ^ k = (((n : ℝ) + 1) ^ r) ^ (k - 1) := by
    rw [← pow_mul, Nat.mul_comm r k, pow_mul, uniformPowerScale_pow n k hk,
      ← pow_mul, Nat.mul_comm (k - 1) r, pow_mul]
  rw [hscale, div_pow]
  field_simp

theorem tendsto_critical_intersection_factorial (k : ℕ) (hk : 2 ≤ k)
    (d : ℕ → Fin k → ℕ) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (hd : ∀ i, Tendsto (fun n => (d n i : ℝ) / uniformPowerScale n k) atTop (𝓝 (x i)))
    (r : ℕ) : Tendsto (fun n => (∏ i, (Nat.descFactorial (d n i) r : ℝ)) /
      (Nat.descFactorial (n + 1) r : ℝ) ^ (k - 1)) atTop (𝓝 ((∏ i, x i) ^ r)) := by
  have hp := tendsto_finset_prod (Finset.univ : Finset (Fin k)) (fun i _ =>
    tendsto_scaled_descFactorial (fun n => d n i) (fun n => uniformPowerScale n k)
      (fun n => uniformPowerScale_pos n k) (tendsto_uniformPowerScale k hk) (x i) (hx i) (hd i) r)
  have hl := hp.div ((tendsto_population_descFactorial r).pow (k - 1)) (by simp)
  simp only [one_pow, div_one, Finset.prod_pow] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (critical_factorial_ratio_normalized n k r (by omega) (by omega) (d n)).symm

end ProbabilityPowering

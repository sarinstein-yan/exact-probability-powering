import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-! # A nonnegative transcript of lower order cannot fit a powered output law -/

noncomputable section

namespace ProbabilityPowering

open Set Filter
open scoped Topology

theorem rare_transcript_coefficient_zero {c d H : ℝ} (hc : 0 ≤ c)
    (hd : 0 < d) (hH : 0 < H) {r k m : ℕ} (hrk : r < k)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      c * ε ^ r * (1 - ε) ^ m * d ≤
        ε ^ k / (ε ^ k + (1 - ε) ^ k * H)) : c = 0 := by
  have hk : 0 < k := (Nat.zero_le r).trans_lt hrk
  let L : ℝ → ℝ := fun ε => c * (1 - ε) ^ m * d * (ε ^ k + (1 - ε) ^ k * H)
  have hineq : ∀ᶠ ε : ℝ in 𝓝[>] 0, L ε ≤ ε ^ (k - r) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hden : 0 < ε ^ k + (1 - ε) ^ k * H :=
      add_pos_of_pos_of_nonneg (pow_pos hε.1 k)
        (mul_nonneg (pow_nonneg (sub_pos.mpr hε.2).le k) hH.le)
    have h := (le_div_iff₀ hden).mp (hbound ε hε.1 hε.2)
    have he : ε ^ k = ε ^ r * ε ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_of_le hrk.le]
    have hm : ε ^ r * L ε ≤ ε ^ r * ε ^ (k - r) := by
      calc
        _ = (c * ε ^ r * (1 - ε) ^ m * d) * (ε ^ k + (1 - ε) ^ k * H) := by
          dsimp only [L]
          ring
        _ ≤ ε ^ k := h
        _ = _ := he
    exact (mul_le_mul_iff_right₀ (pow_pos hε.1 r)).mp hm
  have hLc : Continuous L := by dsimp only [L]; fun_prop
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (c * d * H)) := by
    simpa only [L, sub_zero, one_pow, mul_one, one_mul, zero_pow (Nat.ne_of_gt hk), zero_add] using
      (hLc.tendsto 0).mono_left inf_le_left
  have hRc : Continuous (fun ε : ℝ => ε ^ (k - r)) := by fun_prop
  have hR : Tendsto (fun ε : ℝ => ε ^ (k - r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by omega : k - r ≠ 0)] using
      (hRc.tendsto 0).mono_left inf_le_left
  have hlim : c * d * H ≤ 0 := le_of_tendsto_of_tendsto hL hR hineq
  by_contra hn
  have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hn)
  exact (not_lt_of_ge hlim) (mul_pos (mul_pos hp hd) hH)

end ProbabilityPowering

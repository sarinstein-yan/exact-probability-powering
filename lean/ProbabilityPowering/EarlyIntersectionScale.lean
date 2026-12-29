import ProbabilityPowering.SubsetPairNegativeCorrelation
import ProbabilityPowering.PositiveBoxCutoff

set_option autoImplicit false

/-! # Diverging conditional-mean scale before the critical number of maps -/

noncomputable section
namespace ProbabilityPowering
open Filter Set
open scoped Topology Classical

def normalizedPrefixSizes {m : ℕ} (n k : ℕ) (d : Fin m → ℕ) : Fin m → ℝ :=
  fun i => (d i : ℝ) / uniformPowerScale n k

def uniformEarlyMeanScale (n k m : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (1 - (m : ℝ) / (k : ℝ))

theorem uniformEarlyMeanScale_pos (n k m : ℕ) : 0 < uniformEarlyMeanScale n k m :=
  Real.rpow_pos_of_pos (by positivity) _

theorem uniformEarlyMeanScale_eq (n k m : ℕ) (hm : 0 < m) :
    uniformEarlyMeanScale n k m =
      uniformPowerScale n k ^ m / ((n : ℝ) + 1) ^ (m - 1) := by
  rw [uniformPowerScale, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_natCast ((n : ℝ) + 1) (m - 1), ← Real.rpow_sub (by positivity)]
  unfold uniformEarlyMeanScale
  congr 1
  rw [Nat.cast_sub hm, Nat.cast_one]
  ring

theorem tendsto_uniformEarlyMeanScale (k m : ℕ) (hmk : m < k) :
    Tendsto (fun n => uniformEarlyMeanScale n k m) atTop atTop := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : 0 < 1 - (m : ℝ) / (k : ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_one hk).mpr
    exact_mod_cast hmk
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  exact (tendsto_rpow_atTop he).comp hn

theorem subsetIntersectionMean_normalized (n k m : ℕ) (hm : 0 < m) (d : Fin m → ℕ) :
    subsetIntersectionMean (n + 1) d =
      uniformEarlyMeanScale n k m * ∏ i, normalizedPrefixSizes n k d i := by
  rw [subsetIntersectionMean_eq_ratio hm _ (by omega), uniformEarlyMeanScale_eq n k m hm]
  simp only [normalizedPrefixSizes, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  field_simp [(uniformPowerScale_pos n k).ne']

theorem uniformEarlyMean_lower_on_box (n k m B : ℕ) (hm : 0 < m) (d : Fin m → ℕ)
    (hd : normalizedPrefixSizes n k d ∈ positiveCompactBox m B) :
    uniformEarlyMeanScale n k m * (1 / ((B : ℝ) + 1)) ^ m ≤ subsetIntersectionMean (n + 1) d := by
  rw [subsetIntersectionMean_normalized n k m hm d]
  apply mul_le_mul_of_nonneg_left _ (uniformEarlyMeanScale_pos n k m).le
  have hp := Finset.prod_le_prod
    (s := Finset.univ) (f := fun _ : Fin m => 1 / ((B : ℝ) + 1))
    (g := normalizedPrefixSizes n k d) (fun _ _ => by positivity) (fun i _ => hd.1 i)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

theorem uniformEarlyMean_eventually_large_on_box (k m : ℕ) (hm : 0 < m) (hmk : m < k)
    (B : ℕ) (C : ℝ) :
    ∀ᶠ n in atTop, ∀ d : Fin m → ℕ, normalizedPrefixSizes n k d ∈ positiveCompactBox m B →
      C ≤ subsetIntersectionMean (n + 1) d := by
  have hs : Tendsto (fun n => uniformEarlyMeanScale n k m * (1 / ((B : ℝ) + 1)) ^ m)
      atTop atTop :=
    (tendsto_uniformEarlyMeanScale k m hmk).atTop_mul_const (by positivity)
  filter_upwards [hs.eventually_ge_atTop C] with n hn
  intro d hd
  exact hn.trans (uniformEarlyMean_lower_on_box n k m B hm d hd)

end ProbabilityPowering

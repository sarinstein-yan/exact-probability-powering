import ProbabilityPowering.UniformSubsetJoint

set_option autoImplicit false

/-! # Uniform compact-tail control for the actual normalized size pair -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Topology Classical

theorem uniformBlockLength_lintegral_le (n : ℕ) :
    (∫⁻ B : CollisionBlock (Fin (n + 1)) 2, (B.word.length : ℝ≥0∞)
      ∂(collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure) ≤
        ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) + 1)) := by
  rw [← meanBlockLength, meanBlockLength_eq_collisionTime]
  rw [← ENNReal.ofReal_toReal (collisionTime_mean_ne_top (uniformSource n) (by decide : 0 < 2))]
  exact ENNReal.ofReal_le_ofReal (uniformSquare_mean_le_sqrt n)

theorem uniformBlockSize_tail_le (n : ℕ)
    (S : CollisionBlock (Fin (n + 1)) 2 → Finset (Fin (n + 1)))
    (hS : ∀ B, (S B).card ≤ B.word.length) {R : ℝ} (hR : 0 < R) :
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
      {B | R < (↑(S B).card : ℝ) / Real.sqrt ((n : ℝ) + 1)} ≤ ENNReal.ofReal (2 / R) := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hm : Measurable (fun B : CollisionBlock (Fin (n + 1)) 2 => (B.word.length : ℝ≥0∞)) :=
    measurable_of_countable _
  have ht := meas_ge_le_lintegral_div (μ := (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure)
    hm.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hR hs)) ENNReal.ofReal_ne_top
  calc
    _ ≤ (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
        {B | ENNReal.ofReal (R * Real.sqrt ((n : ℝ) + 1)) ≤ (B.word.length : ℝ≥0∞)} := by
      apply measure_mono
      intro B hB
      change R < (↑(S B).card : ℝ) / Real.sqrt ((n : ℝ) + 1) at hB
      have hb : R * Real.sqrt ((n : ℝ) + 1) ≤ (B.word.length : ℝ) :=
        ((lt_div_iff₀ hs).mp hB).le.trans (by exact_mod_cast hS B)
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hb
    _ ≤ _ := ht
    _ ≤ ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) + 1)) /
        ENNReal.ofReal (R * Real.sqrt ((n : ℝ) + 1)) := by
      exact mul_le_mul_left (uniformBlockLength_lintegral_le n) _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (mul_pos hR hs)]
      congr 1
      field_simp

theorem uniformSeenSizeLaw_Ioi_le (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (uniformSeenSizeLaw n : Measure ℝ) (Ioi R) ≤ ENNReal.ofReal (2 / R) := by
  change ((collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map
    (fun B => (B.word.toFinset.card : ℝ) / Real.sqrt ((n : ℝ) + 1))) (Ioi R) ≤ _
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
  exact uniformBlockSize_tail_le n (fun B => B.word.toFinset)
    (fun B => B.word.toFinset_card_le) hR

theorem uniformExemptSizeLaw_Ioi_le (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (uniformExemptSizeLaw n : Measure ℝ) (Ioi R) ≤ ENNReal.ofReal (2 / R) := by
  change ((collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure.map
    (fun B => (B.toCollisionMap.exempt.card : ℝ) / Real.sqrt ((n : ℝ) + 1))) (Ioi R) ≤ _
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
  exact uniformBlockSize_tail_le n (fun B => B.toCollisionMap.exempt)
    (fun B => by rw [B.square_exempt_card]; exact Nat.sub_le _ _) hR

def uniformSizeOutsideProbability (n : ℕ) (R : ℝ) : ℝ :=
  (uniformSizePairLaw n : Measure (ℝ × ℝ)).real ((Ioi R ×ˢ univ) ∪ (univ ×ˢ Ioi R))

theorem uniformSizeOutsideProbability_le (n : ℕ) {R : ℝ} (hR : 0 < R) :
    uniformSizeOutsideProbability n R ≤ 4 / R := by
  have hs : (uniformSeenSizeLaw n : Measure ℝ).real (Ioi R) ≤ 2 / R :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (uniformSeenSizeLaw_Ioi_le n hR)
  have he : (uniformExemptSizeLaw n : Measure ℝ).real (Ioi R) ≤ 2 / R :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (uniformExemptSizeLaw_Ioi_le n hR)
  rw [uniformSizeOutsideProbability, uniformSizePairLaw_eq_prod]
  change ((uniformSeenSizeLaw n : Measure ℝ).prod (uniformExemptSizeLaw n : Measure ℝ)).real _ ≤ _
  calc
    _ ≤ ((uniformSeenSizeLaw n : Measure ℝ).prod (uniformExemptSizeLaw n : Measure ℝ)).real
        (Ioi R ×ˢ univ) +
        ((uniformSeenSizeLaw n : Measure ℝ).prod (uniformExemptSizeLaw n : Measure ℝ)).real
        (univ ×ˢ Ioi R) := measureReal_union_le _ _
    _ = (uniformSeenSizeLaw n : Measure ℝ).real (Ioi R) +
        (uniformExemptSizeLaw n : Measure ℝ).real (Ioi R) := by
      simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
    _ ≤ 2 / R + 2 / R := add_le_add hs he
    _ = _ := by ring

theorem uniformSizeOutsideProbability_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, uniformSizeOutsideProbability n R ≤ ε := by
  refine ⟨4 / ε, by positivity, fun n => ?_⟩
  have h := uniformSizeOutsideProbability_le n (by positivity : 0 < 4 / ε)
  have he : (4 : ℝ) / (4 / ε) = ε := by rw [div_div_eq_mul_div]; ring
  rwa [he] at h

end ProbabilityPowering

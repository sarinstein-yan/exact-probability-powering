import ProbabilityPowering.PowerLaw
import ProbabilityPowering.CollisionBlock
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

/-! # A rare-label family of source distributions for universal exactness -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

def rareLabelSource (a : α) (h : PMF α) (ε : ℝ≥0) (hε : ε ≤ 1) : PMF α :=
  (PMF.bernoulli ε hε).bind (fun b => cond b (PMF.pure a) h)

theorem rareLabelSource_apply (a : α) (h : PMF α) (ε : ℝ≥0) (hε : ε ≤ 1) (b : α) :
    rareLabelSource a h ε hε b =
      (ε : ℝ≥0∞) * (if b = a then 1 else 0) + ((1 - ε : ℝ≥0) : ℝ≥0∞) * h b := by
  simp [rareLabelSource, PMF.bind_apply, tsum_fintype, PMF.pure_apply, eq_comm]

theorem rareLabelSource_self (a : α) (h : PMF α) (ha : h a = 0)
    (ε : ℝ≥0) (hε : ε ≤ 1) : rareLabelSource a h ε hε a = ε := by
  simp [rareLabelSource_apply, ha]

theorem rareLabelSource_other (a : α) (h : PMF α) (ε : ℝ≥0) (hε : ε ≤ 1)
    {b : α} (hb : b ≠ a) :
    rareLabelSource a h ε hε b = ((1 - ε : ℝ≥0) : ℝ≥0∞) * h b := by
  simp only [rareLabelSource_apply, if_neg hb, mul_zero, zero_add]

theorem mass_rareLabelSource (a : α) (h : PMF α) (ha : h a = 0)
    (ε : ℝ≥0) (hε : ε ≤ 1) (b : α) :
    mass (rareLabelSource a h ε hε) b =
      if b = a then (ε : ℝ) else (1 - (ε : ℝ)) * mass h b := by
  by_cases hb : b = a
  · subst b
    simp [mass, rareLabelSource_self a h ha]
  · simp only [mass, rareLabelSource_other a h ε hε hb, if_neg hb, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_sub hε, NNReal.coe_one]

theorem rareLabelSource_powerSum (a : α) (h : PMF α) (ha : h a = 0)
    (ε : ℝ≥0) (hε : ε ≤ 1) {k : ℕ} (hk : 0 < k) :
    powerSum (rareLabelSource a h ε hε) k =
      (ε : ℝ≥0∞) ^ k + ((1 - ε : ℝ≥0) : ℝ≥0∞) ^ k * powerSum h k := by
  rw [powerSum, ENNReal.tsum_eq_add_tsum_ite a, rareLabelSource_self a h ha]
  congr 1
  rw [powerSum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  by_cases hb : b = a
  · simp [hb, ha, zero_pow (Nat.ne_of_gt hk)]
  · simp [hb, rareLabelSource_other a h ε hε hb, mul_pow]

theorem rareLabelSource_realPowerSum (a : α) (h : PMF α) (ha : h a = 0)
    (ε : ℝ≥0) (hε : ε ≤ 1) {k : ℕ} (hk : 0 < k) :
    realPowerSum (rareLabelSource a h ε hε) k =
      (ε : ℝ) ^ k + (1 - (ε : ℝ)) ^ k * realPowerSum h k := by
  rw [realPowerSum, rareLabelSource_powerSum a h ha ε hε hk,
    ENNReal.toReal_add (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (powerSum_ne_top h hk))]
  simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_mul, NNReal.coe_sub hε,
    NNReal.coe_one, realPowerSum]

theorem mass_powered_rareLabelSource (a : α) (h : PMF α) (ha : h a = 0)
    (ε : ℝ≥0) (hε : ε ≤ 1) {k : ℕ} (hk : 0 < k) :
    mass (powered (rareLabelSource a h ε hε) k hk) a =
      (ε : ℝ) ^ k / ((ε : ℝ) ^ k + (1 - (ε : ℝ)) ^ k * realPowerSum h k) := by
  rw [powered_mass, mass_rareLabelSource a h ha, if_pos rfl,
    rareLabelSource_realPowerSum a h ha ε hε hk]

theorem exists_outside_source [Nontrivial α] (w : List α) (a : α) :
    ∃ h : PMF α, h a = 0 ∧ ∀ b ∈ w, b ≠ a → h b ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_ne a
  let S : Finset α := insert b (w.toFinset.erase a)
  have hS : S.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  refine ⟨PMF.uniformOfFinset S hS, ?_, ?_⟩
  · apply PMF.uniformOfFinset_apply_of_notMem hS
    simp only [S, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      or_false]
    exact Ne.symm hb
  · intro c hc hca
    apply (PMF.mem_support_iff _ c).mp
    rw [PMF.support_uniformOfFinset]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hca, List.mem_toFinset.mpr hc⟩)

omit [DecidableEq α] in
theorem wordWeight_toReal (p : α → ℝ≥0∞) (w : List α) :
    (wordWeight p w).toReal = wordWeight (fun b => (p b).toReal) w := by
  induction w with
  | nil => simp
  | cons b w ih => simp only [wordWeight_cons, ENNReal.toReal_mul, ih]

omit [DecidableEq α] in
theorem wordWeight_real_pos (p : α → ℝ) (w : List α) (hp : ∀ b ∈ w, 0 < p b) :
    0 < wordWeight p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons b w ih =>
    exact mul_pos (hp b (List.mem_cons_self)) (ih (fun c hc => hp c (List.mem_cons_of_mem b hc)))

theorem wordWeight_split_label (a : α) (x y : ℝ) (h : α → ℝ) (w : List α) :
    wordWeight (fun b => if b = a then x else y * h b) w =
      x ^ w.count a * y ^ (w.length - w.count a) * wordWeight h (w.filter (fun b => b ≠ a)) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases hb : b = a
    · subst b
      simp [wordWeight_cons, ih, pow_succ]
      ring
    · have hc := List.count_le_length (a := a) (l := w)
      have hn : w.length + 1 - w.count a = (w.length - w.count a) + 1 := by omega
      simp [wordWeight_cons, ih, hb, hn, pow_succ]
      ring

theorem rareLabelSource_wordWeight (a : α) (h : PMF α) (ha : h a = 0)
    (ε : ℝ≥0) (hε : ε ≤ 1) (w : List α) :
    (wordWeight (rareLabelSource a h ε hε) w).toReal =
      (ε : ℝ) ^ w.count a * (1 - (ε : ℝ)) ^ (w.length - w.count a) *
        wordWeight (mass h) (w.filter (fun b => b ≠ a)) := by
  rw [wordWeight_toReal]
  change wordWeight (mass (rareLabelSource a h ε hε)) w = _
  rw [show mass (rareLabelSource a h ε hε) =
    (fun b => if b = a then (ε : ℝ) else (1 - (ε : ℝ)) * mass h b) from
      funext (mass_rareLabelSource a h ha ε hε)]
  exact wordWeight_split_label a ε (1 - (ε : ℝ)) (mass h) w

end ProbabilityPowering

import ProbabilityPowering.CountProfileCoefficient
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.List.Permutation
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

/-! # The literal number of legal prefix orderings

The weighted multinomial law also gives the cardinality of the finite set
of words with a prescribed profile. This supplies the explicit combinatorial
count quoted in the manuscript in addition to its transition formula.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α]

def profileOrderings (c : α →₀ ℕ) : Finset (List α) :=
  c.toMultiset.toList.permutations.toFinset

theorem mem_profileOrderings_iff (c : α →₀ ℕ) (w : List α) :
    w ∈ profileOrderings c ↔ wordProfile w = c := by
  rw [profileOrderings, List.mem_toFinset, List.mem_permutations,
    ← Multiset.coe_eq_coe, Multiset.coe_toList, wordProfile, Multiset.toFinsupp_eq_iff]

theorem wordProfile_members (c : α →₀ ℕ) (w : List α) (hw : wordProfile w = c)
    (a : α) (ha : a ∈ w) : a ∈ c.support := by
  apply Finsupp.mem_support_iff.mpr
  have hp := List.count_pos_iff.mpr ha
  rw [← wordProfile_apply w a, hw] at hp
  exact ne_of_gt hp

omit [DecidableEq α] in
theorem wordWeight_constant_on_members (p : α → ℝ≥0∞) (r : ℝ≥0∞) (w : List α)
    (h : ∀ a ∈ w, p a = r) : wordWeight p w = r ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordWeight_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    simp [pow_succ, mul_comm]

omit [DecidableEq α] in
theorem profileMonomial_uniform (c : α →₀ ℕ) (hc : c.support.Nonempty) :
    profileMonomial (PMF.uniformOfFinset c.support hc) c =
      (c.support.card : ℝ≥0∞)⁻¹ ^ profileSize c := by
  unfold profileMonomial Finsupp.prod
  calc
    _ = ∏ a ∈ c.support, (c.support.card : ℝ≥0∞)⁻¹ ^ c a := by
      apply Finset.prod_congr rfl
      intro a ha
      change (PMF.uniformOfFinset c.support hc) a ^ c a = _
      rw [PMF.uniformOfFinset_apply_of_mem hc ha]
    _ = _ := Finset.prod_pow_eq_pow_sum c.support c _

theorem profileOrderings_card_real (c : α →₀ ℕ) :
    ((profileOrderings c).card : ℝ) =
      ((profileSize c).factorial : ℝ) / (profileFactorial c : ℝ) := by
  by_cases hc : c = 0
  · subst c
    norm_num [profileOrderings, profileSize, profileFactorial]
  · have hs : c.support.Nonempty := by
      by_contra h
      apply hc
      exact Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    let p := PMF.uniformOfFinset c.support hs
    let r : ℝ≥0∞ := (c.support.card : ℝ≥0∞)⁻¹
    letI : Fintype {w : List α // wordProfile w = c} :=
      Fintype.ofFinset (profileOrderings c) (mem_profileOrderings_iff c)
    have hcard : Fintype.card {w : List α // wordProfile w = c} = (profileOrderings c).card :=
      Fintype.card_ofFinset (profileOrderings c) (mem_profileOrderings_iff c)
    have hw (w : {w : List α // wordProfile w = c}) : wordWeight p w.val = r ^ profileSize c := by
      have hl : w.val.length = profileSize c := by rw [← wordProfile_size w.val, w.property]
      rw [← hl]
      apply wordWeight_constant_on_members
      intro a ha
      exact PMF.uniformOfFinset_apply_of_mem hs (wordProfile_members c w.val w.property a ha)
    have he := wordProfile_weight_sum p c
    rw [tsum_fintype] at he
    simp only [hw, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at he
    rw [profileWeight_eq, profileMonomial_uniform c hs] at he
    have hnat : (c.support.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hs).ne'
    have hr0 : r ^ profileSize c ≠ 0 :=
      pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    have hrt : r ^ profileSize c ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hnat)
    have he' : ((profileOrderings c).card : ℝ≥0∞) * r ^ profileSize c =
        (((profileSize c).factorial : ℝ≥0∞) / (profileFactorial c : ℝ≥0∞)) *
          r ^ profileSize c := by
      calc
        _ = _ := he
        _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
    have heq := (ENNReal.mul_left_inj hr0 hrt).mp he'
    have hreal := congrArg ENNReal.toReal heq
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast] using hreal

theorem profileOrderings_card_mul_factorial (c : α →₀ ℕ) :
    (profileOrderings c).card * profileFactorial c = (profileSize c).factorial := by
  have hf : (profileFactorial c : ℝ) ≠ 0 := by exact_mod_cast profileFactorial_ne_zero c
  have h := (eq_div_iff hf).mp (profileOrderings_card_real c)
  exact_mod_cast h

theorem residual_profile_ordering_count {k : ℕ} {x y : α} (c : ResidualProfiles k x y) :
    ((profileOrderings (c.val + Finsupp.single y (k - 1))).card : ℝ) =
      ((k - 1 + profileSize c.val).factorial : ℝ) /
        (((k - 1).factorial : ℝ) * (profileFactorial c.val : ℝ)) := by
  rw [profileOrderings_card_real, profileSize_add, profileSize_single,
    profileFactorial_add_single c.val y (k - 1) c.property.2.1, Nat.cast_mul,
    Nat.add_comm (profileSize c.val), mul_comm (profileFactorial c.val : ℝ)]

omit [DecidableEq α] in
theorem residualProfiles_countable [Countable α] (k : ℕ) (x y : α) :
    Countable (ResidualProfiles k x y) := inferInstance

end ProbabilityPowering

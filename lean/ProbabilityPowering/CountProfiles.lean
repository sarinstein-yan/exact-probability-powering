import ProbabilityPowering.MultinomialCounts
import Mathlib.Data.Finsupp.Multiset

set_option autoImplicit false

/-! # Finite count profiles on an unrestricted label universe

The finite reduction keeps every label in the prescribed profile separately
and merges all other labels into a single category with prescribed count zero.
It does not restrict the support of the original source.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α]

def wordProfile (w : List α) : α →₀ ℕ := (w : Multiset α).toFinsupp

@[simp] theorem wordProfile_apply (w : List α) (a : α) : wordProfile w a = w.count a := by
  simp [wordProfile]

def profileSize (c : α →₀ ℕ) : ℕ := c.sum (fun _ n => n)

@[simp] theorem wordProfile_size (w : List α) : profileSize (wordProfile w) = w.length := by
  exact Multiset.toFinsupp_sum_eq (w : Multiset α)

theorem wordProfile_eq_iff (w : List α) (c : α →₀ ℕ) :
    wordProfile w = c ↔ wordCounts w = (c : α → ℕ) := by
  constructor
  · intro h
    funext a
    simpa only [wordProfile_apply, wordCounts] using congrArg (fun d : α →₀ ℕ => d a) h
  · intro h
    apply Finsupp.ext
    intro a
    simpa only [wordProfile_apply, wordCounts] using congrFun h a

def finiteProfile (c : α →₀ ℕ) : Option {a // a ∈ c.support} → ℕ
  | none => 0
  | some a => c a

omit [DecidableEq α] in
theorem finiteProfile_total (c : α →₀ ℕ) :
    (∑ a, finiteProfile c a) = profileSize c := by
  rw [Fintype.sum_option]
  simp only [finiteProfile, zero_add]
  exact Finset.sum_coe_sort c.support (fun a => c a)

theorem wordCounts_zero_iff (w : List α) (a : α) : wordCounts w a = 0 ↔ a ∉ w := by
  simp only [wordCounts, List.count_eq_zero]

theorem wordCounts_lump_some (s : Finset α) (w : List α) (a : {a // a ∈ s}) :
    wordCounts (w.map (lumpLabel s)) (some a) = wordCounts w a := by
  simp only [wordCounts, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro b hb
  simp only [Function.comp_apply, beq_iff_eq, lumpLabel_eq_some_iff]

theorem wordCounts_lump_profile_iff (c : α →₀ ℕ) (w : List α) :
    wordCounts (w.map (lumpLabel c.support)) = finiteProfile c ↔
      wordCounts w = (c : α → ℕ) := by
  constructor
  · intro h
    funext a
    by_cases ha : a ∈ c.support
    · have hc := congrFun h (some ⟨a, ha⟩)
      simpa only [wordCounts_lump_some, finiteProfile] using hc
    · have hn : wordCounts (w.map (lumpLabel c.support)) none = 0 := congrFun h none
      have hnot : a ∉ w := by
        intro hw
        apply (wordCounts_zero_iff _ _).mp hn
        exact List.mem_map.mpr ⟨a, hw, (lumpLabel_eq_none_iff c.support a).mpr ha⟩
      change w.count a = c a
      rw [List.count_eq_zero.mpr hnot, Finsupp.notMem_support_iff.mp ha]
  · intro h
    funext a
    cases a with
    | none =>
      apply (wordCounts_zero_iff _ _).mpr
      intro hnone
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hnone
      have hn := (lumpLabel_eq_none_iff c.support b).mp he
      have hc : w.count b = c b := congrFun h b
      have hz : c b = 0 := Finsupp.notMem_support_iff.mp hn
      exact (List.count_eq_zero.mp (hc.trans hz)) hb
    | some a =>
      simpa only [wordCounts_lump_some, finiteProfile] using congrFun h a.val

theorem iidCountLaw_profile_projection (p : PMF α) (n : ℕ) (c : α →₀ ℕ) :
    iidCountLaw (p.map (lumpLabel c.support)) n (finiteProfile c) =
      iidCountLaw p n (c : α → ℕ) := by
  rw [iidCountLaw, ← iidList_map, PMF.map_comp, PMF.map_apply, iidCountLaw, PMF.map_apply]
  apply tsum_congr
  intro w
  have he : (finiteProfile c = wordCounts (w.map (lumpLabel c.support))) ↔
      ((c : α → ℕ) = wordCounts w) :=
    eq_comm.trans ((wordCounts_lump_profile_iff c w).trans eq_comm)
  simp only [Function.comp_def, he]

def profileCountWeight (p : PMF α) (c : α →₀ ℕ) : ℝ :=
  c.prod (fun a n => mass p a ^ n / (n.factorial : ℝ))

theorem finiteProfile_countWeight (p : PMF α) (c : α →₀ ℕ) :
    countWeight (p.map (lumpLabel c.support)) (finiteProfile c) = profileCountWeight p c := by
  rw [countWeight, Fintype.prod_option]
  simp only [finiteProfile, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  calc
    _ = ∏ a : {a // a ∈ c.support}, mass p a ^ c a / ((c a).factorial : ℝ) := by
      apply Finset.prod_congr rfl
      intro a ha
      rw [mass, lumped_source_some]
      rfl
    _ = _ := by
      unfold profileCountWeight Finsupp.prod
      exact Finset.prod_coe_sort c.support (fun a => mass p a ^ c a / ((c a).factorial : ℝ))

/-- The full multinomial formula for each finitely supported count profile;
the original PMF may have infinite support. -/
theorem iidCountLaw_profile_mass (p : PMF α) (c : α →₀ ℕ) :
    mass (iidCountLaw p (profileSize c)) (c : α → ℕ) =
      ((profileSize c).factorial : ℝ) * profileCountWeight p c := by
  rw [mass, ← iidCountLaw_profile_projection]
  change mass (iidCountLaw (p.map (lumpLabel c.support)) (profileSize c)) (finiteProfile c) = _
  rw [iidCountLaw_mass _ _ _ (finiteProfile_total c), finiteProfile_countWeight]

def iidProfileLaw (p : PMF α) (n : ℕ) : PMF (α →₀ ℕ) := (iidList p n).map wordProfile

theorem iidProfileLaw_eq_countLaw (p : PMF α) (n : ℕ) (c : α →₀ ℕ) :
    iidProfileLaw p n c = iidCountLaw p n (c : α → ℕ) := by
  rw [iidProfileLaw, PMF.map_apply, iidCountLaw, PMF.map_apply]
  apply tsum_congr
  intro w
  have he : c = wordProfile w ↔ (c : α → ℕ) = wordCounts w :=
    eq_comm.trans ((wordProfile_eq_iff w c).trans eq_comm)
  simp only [he]

end ProbabilityPowering

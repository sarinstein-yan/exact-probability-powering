import ProbabilityPowering.CountProfiles

set_option autoImplicit false

/-! # Exact factorial weights of finite count profiles -/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α]

def profileMonomial (p : α → ℝ≥0∞) (c : α →₀ ℕ) : ℝ≥0∞ :=
  c.prod (fun a n => p a ^ n)

def profileFactorial (c : α →₀ ℕ) : ℕ := c.prod (fun _ n => n.factorial)

def profileWeight (p : PMF α) (c : α →₀ ℕ) : ℝ≥0∞ :=
  c.prod (fun a n => p a ^ n / (n.factorial : ℝ≥0∞))

omit [DecidableEq α] in
theorem profileFactorial_ne_zero (c : α →₀ ℕ) : profileFactorial c ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun a _ => Nat.factorial_ne_zero (c a))

omit [DecidableEq α] in
theorem profileWeight_eq (p : PMF α) (c : α →₀ ℕ) :
    profileWeight p c = profileMonomial p c / (profileFactorial c : ℝ≥0∞) := by
  simp only [profileWeight, profileMonomial, profileFactorial, Finsupp.prod, Nat.cast_prod]
  exact ENNReal.prod_div_distrib_of_ne_top (fun a _ => ENNReal.natCast_ne_top (c a).factorial)

omit [DecidableEq α] in
theorem ofReal_profileCountWeight (p : PMF α) (c : α →₀ ℕ) :
    ENNReal.ofReal (profileCountWeight p c) = profileWeight p c := by
  unfold profileCountWeight profileWeight Finsupp.prod
  rw [ENNReal.ofReal_prod_of_nonneg (fun a _ =>
    div_nonneg (pow_nonneg (mass_nonneg p a) _) (Nat.cast_nonneg _))]
  apply Finset.prod_congr rfl
  intro a ha
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos (c a)),
    ENNReal.ofReal_pow (mass_nonneg p a), mass,
    ENNReal.ofReal_toReal (p.apply_ne_top a), ENNReal.ofReal_natCast]

theorem iidProfileLaw_profile_apply (p : PMF α) (c : α →₀ ℕ) :
    iidProfileLaw p (profileSize c) c =
      ((profileSize c).factorial : ℝ≥0∞) * profileWeight p c := by
  rw [iidProfileLaw_eq_countLaw,
    ← ENNReal.ofReal_toReal ((iidCountLaw p (profileSize c)).apply_ne_top (c : α → ℕ))]
  change ENNReal.ofReal (mass (iidCountLaw p (profileSize c)) (c : α → ℕ)) = _
  rw [iidCountLaw_profile_mass, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ofReal_profileCountWeight]

theorem wordProfile_weight_sum (p : PMF α) (c : α →₀ ℕ) :
    (∑' w : {w : List α // wordProfile w = c}, wordWeight p w.val) =
      ((profileSize c).factorial : ℝ≥0∞) * profileWeight p c := by
  rw [← iidProfileLaw_profile_apply, iidProfileLaw, PMF.map_apply]
  trans ∑' w : List α, if wordProfile w = c then wordWeight p w else 0
  · simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
      tsum_subtype {w : List α | wordProfile w = c} (wordWeight p)
  apply tsum_congr
  intro w
  by_cases hw : wordProfile w = c
  · have hl : w.length = profileSize c := by rw [← wordProfile_size w, hw]
    simp [hw, iidList_apply, hl]
  · simp [hw, Ne.symm hw]

omit [DecidableEq α] in
theorem profileSize_add (c d : α →₀ ℕ) :
    profileSize (c + d) = profileSize c + profileSize d := by
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [DecidableEq α] in
theorem profileSize_single (a : α) (n : ℕ) : profileSize (Finsupp.single a n) = n := by
  exact Finsupp.sum_single_index rfl

omit [DecidableEq α] in
theorem profileMonomial_add (p : α → ℝ≥0∞) (c d : α →₀ ℕ) :
    profileMonomial p (c + d) = profileMonomial p c * profileMonomial p d := by
  exact Finsupp.prod_add_index' (fun a => pow_zero (p a)) (fun a n m => pow_add (p a) n m)

omit [DecidableEq α] in
theorem profileMonomial_single (p : α → ℝ≥0∞) (a : α) (n : ℕ) :
    profileMonomial p (Finsupp.single a n) = p a ^ n := by
  exact Finsupp.prod_single_index (pow_zero (p a))

omit [DecidableEq α] in
theorem profileFactorial_add_single (c : α →₀ ℕ) (a : α) (n : ℕ) (ha : c a = 0) :
    profileFactorial (c + Finsupp.single a n) = profileFactorial c * n.factorial := by
  have hd : Disjoint c.support (Finsupp.single a n).support := by
    apply Finset.disjoint_left.mpr
    intro b hb hc
    have he : b = a := ((Finsupp.mem_support_single b a n).mp hc).1
    subst b
    exact (Finsupp.mem_support_iff.mp hb) ha
  rw [profileFactorial, Finsupp.prod_add_index_of_disjoint hd,
    Finsupp.prod_single_index Nat.factorial_zero]
  rfl

end ProbabilityPowering

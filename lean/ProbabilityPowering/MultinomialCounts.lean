import ProbabilityPowering.CountVector

set_option autoImplicit false

/-!
# The multinomial count formula derived from the IID-word recurrence

The formula is proved for arbitrary real source probabilities on a finite
label type, including zero masses. It will be mixed over the actual Poisson
arrival count and projected back to countable sources.
-/

noncomputable section

namespace ProbabilityPowering

open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

def countWeight (p : PMF α) (g : α → ℕ) : ℝ :=
  ∏ a, mass p a ^ g a / (g a).factorial

omit [DecidableEq α] in
theorem countWeight_nonneg (p : PMF α) (g : α → ℕ) : 0 ≤ countWeight p g := by
  apply Finset.prod_nonneg
  intro a ha
  exact div_nonneg (pow_nonneg (mass_nonneg p a) _) (Nat.cast_nonneg _)

theorem power_factorial_decrement (x : ℝ) (n : ℕ) (hn : 0 < n) :
    x * (x ^ (n - 1) / ((n - 1).factorial : ℝ)) =
      (n : ℝ) * (x ^ n / (n.factorial : ℝ)) := by
  cases n with
  | zero => omega
  | succ n =>
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    field_simp

theorem countWeight_decrement (p : PMF α) (g : α → ℕ) (a : α) (ha : 0 < g a) :
    mass p a * countWeight p (decrementCount a g) = (g a : ℝ) * countWeight p g := by
  have hd : countWeight p (decrementCount a g) =
      (mass p a ^ (g a - 1) / ((g a - 1).factorial : ℝ)) *
        ∏ b ∈ Finset.univ.erase a, mass p b ^ g b / (g b).factorial := by
    rw [countWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    congr 1
    · simp [decrementCount]
    · apply Finset.prod_congr rfl
      intro b hb
      simp [decrementCount, (Finset.mem_erase.mp hb).1]
  have hg : countWeight p g =
      (mass p a ^ g a / (g a).factorial) *
        ∏ b ∈ Finset.univ.erase a, mass p b ^ g b / (g b).factorial :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm
  rw [hd, hg, ← mul_assoc, power_factorial_decrement (mass p a) (g a) ha, mul_assoc]

theorem iidCountLaw_succ_mass (p : PMF α) (n : ℕ) (g : α → ℕ) :
    mass (iidCountLaw p (n + 1)) g =
      ∑ a, mass p a * (if 0 < g a then mass (iidCountLaw p n) (decrementCount a g) else 0) := by
  rw [mass, iidCountLaw_succ_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) (by
    split_ifs
    · exact (iidCountLaw p n).apply_ne_top _
    · exact ENNReal.zero_ne_top))]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hg : 0 < g a <;> simp [mass, hg, ENNReal.toReal_mul]

theorem iidCountLaw_mass (p : PMF α) (n : ℕ) (g : α → ℕ) (hg : (∑ a, g a) = n) :
    mass (iidCountLaw p n) g = (n.factorial : ℝ) * countWeight p g := by
  induction n generalizing g with
  | zero =>
    have hz : g = fun _ => 0 := by
      funext a
      have hle : g a ≤ ∑ b, g b :=
        Finset.single_le_sum (fun b _ => Nat.zero_le (g b)) (Finset.mem_univ a)
      omega
    subst g
    simp [iidCountLaw_zero, mass, PMF.pure_apply, countWeight]
  | succ n ih =>
    rw [iidCountLaw_succ_mass]
    calc
      (∑ a, mass p a * (if 0 < g a then mass (iidCountLaw p n) (decrementCount a g) else 0)) =
          ∑ a, (n.factorial : ℝ) * (g a : ℝ) * countWeight p g := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hga : 0 < g a
        · have htotal : (∑ b, decrementCount a g b) = n := by
            have hd := sum_decrementCount a g hga
            omega
          rw [if_pos hga, ih (decrementCount a g) htotal]
          calc
            mass p a * ((n.factorial : ℝ) * countWeight p (decrementCount a g)) =
                (n.factorial : ℝ) * (mass p a * countWeight p (decrementCount a g)) := by ring
            _ = _ := by rw [countWeight_decrement p g a hga, mul_assoc]
        · have hz : g a = 0 := by omega
          simp [hz]
      _ = (n.factorial : ℝ) * (∑ a, (g a : ℝ)) * countWeight p g := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = ((n + 1).factorial : ℝ) * countWeight p g := by
        rw [← Nat.cast_sum, hg, Nat.factorial_succ]
        push_cast
        ring

theorem iidCountLaw_apply (p : PMF α) (n : ℕ) (g : α → ℕ) :
    iidCountLaw p n g =
      if (∑ a, g a) = n then ENNReal.ofReal ((n.factorial : ℝ) * countWeight p g) else 0 := by
  by_cases hg : (∑ a, g a) = n
  · rw [if_pos hg, ← iidCountLaw_mass p n g hg, mass,
      ENNReal.ofReal_toReal ((iidCountLaw p n).apply_ne_top g)]
  · rw [if_neg hg, iidCountLaw_apply_eq_zero p n g hg]

theorem markedCountLaw_apply_finite (p : PMF α) (t : ℝ≥0) (g : α → ℕ) :
    markedCountLaw p t g = ProbabilityTheory.poissonPMF t (∑ a, g a) *
      ENNReal.ofReal (((∑ a, g a).factorial : ℝ) * countWeight p g) := by
  rw [markedCountLaw_eq_bind, PMF.bind_apply, tsum_eq_single (∑ a, g a)]
  · rw [iidCountLaw_apply, if_pos rfl]
  · intro n hn
    rw [iidCountLaw_apply_eq_zero p n g (Ne.symm hn), mul_zero]

end ProbabilityPowering

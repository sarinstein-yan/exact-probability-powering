import ProbabilityPowering.HypergeometricIntersection

set_option autoImplicit false

/-! # The unconditional exact mixture for the empty-intersection event -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

theorem hypergeometricAvoidance_le_one (N a d : ℕ) : hypergeometricAvoidance N a d ≤ 1 := by
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  exact_mod_cast Nat.choose_le_choose d (Nat.sub_le N a)

theorem hypergeometricAvoidance_ne_top (N a d : ℕ) : hypergeometricAvoidance N a d ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hypergeometricAvoidance_le_one N a d)

variable {α : Type*} [DecidableEq α] [Fintype α]

local instance subsetMixtureMeasurable : MeasurableSpace (Finset α) := ⊤

/-- All size pairs partition the actual disjointness event. No limiting assertion
is used to derive this finite-source mixture. -/
theorem independentSubsetPairLaw_disjoint_probability (p q : PMF (Finset α))
    (hq : SubsetExchangeable q) :
    (independentSubsetPairLaw p q).toMeasure {st | Disjoint st.1 st.2} =
      ∑' a : ℕ, ∑' b : ℕ, p.map Finset.card a * q.map Finset.card b *
        hypergeometricAvoidance (Fintype.card α) a b := by
  let E : ℕ × ℕ → Set (Finset α × Finset α) :=
    fun ab => {st | st.1.card = ab.1 ∧ st.2.card = ab.2 ∧ Disjoint st.1 st.2}
  have hm (ab : ℕ × ℕ) : MeasurableSet (E ab) := (Set.to_countable (E ab)).measurableSet
  have hd : Pairwise (fun ab cd => Disjoint (E ab) (E cd)) := by
    intro ab cd hne
    apply Set.disjoint_left.mpr
    intro st hab hcd
    exact hne (Prod.ext (hab.1.symm.trans hcd.1) (hab.2.1.symm.trans hcd.2.1))
  have he : {st : Finset α × Finset α | Disjoint st.1 st.2} = ⋃ ab : ℕ × ℕ, E ab := by
    ext st
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨(st.1.card, st.2.card), rfl, rfl, h⟩
    · rintro ⟨ab, h⟩
      exact h.2.2
  rw [he, measure_iUnion hd hm]
  calc
    (∑' ab : ℕ × ℕ, (independentSubsetPairLaw p q).toMeasure (E ab)) =
        ∑' ab : ℕ × ℕ, p.map Finset.card ab.1 * q.map Finset.card ab.2 *
          hypergeometricAvoidance (Fintype.card α) ab.1 ab.2 := by
      apply tsum_congr
      intro ab
      rw [PMF.toMeasure_apply_eq_toOuterMeasure]
      exact independentSubsetPairLaw_disjoint_sizes p q hq ab.1 ab.2
    _ = _ := ENNReal.tsum_prod (f := fun a b : ℕ =>
      p.map Finset.card a * q.map Finset.card b *
        hypergeometricAvoidance (Fintype.card α) a b)

end ProbabilityPowering

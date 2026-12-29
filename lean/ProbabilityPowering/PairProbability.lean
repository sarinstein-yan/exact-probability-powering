import ProbabilityPowering.PairEvents
import ProbabilityPowering.CountGroups

set_option autoImplicit false

/-! # Exact probabilities of the pair-merger count events -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

def outsidePair (x z : α) : Set α := ({x, z} : Set α)ᶜ

omit [DecidableEq α] in
theorem mem_outsidePair (x z a : α) : a ∈ outsidePair x z ↔ a ≠ x ∧ a ≠ z := by
  simp [outsidePair]

def pairCountBox (x z : α) (U V W : Set ℕ) : Set (α → ℕ) :=
  {c | c x ∈ U ∧ c z ∈ V ∧ ∀ a, a ≠ x → a ≠ z → c a ∈ W}

variable [Countable α]

omit [DecidableEq α] in
theorem measurableSet_pairCountBox (x z : α) (U V W : Set ℕ) :
    MeasurableSet (pairCountBox x z U V W) := by
  have hrest : MeasurableSet {c : α → ℕ | ∀ a, a ≠ x → a ≠ z → c a ∈ W} := by
    have he : {c : α → ℕ | ∀ a, a ≠ x → a ≠ z → c a ∈ W} =
        ⋂ a : α, ⋂ _ : a ≠ x, ⋂ _ : a ≠ z, {c : α → ℕ | c a ∈ W} := by
      ext c
      simp
    rw [he]
    exact MeasurableSet.iInter (fun a => MeasurableSet.iInter (fun _ =>
      MeasurableSet.iInter (fun _ => ((Set.to_countable W).measurableSet).preimage (measurable_pi_apply a))))
  exact (((Set.to_countable U).measurableSet).preimage (measurable_pi_apply x)).inter
    ((((Set.to_countable V).measurableSet).preimage (measurable_pi_apply z)).inter hrest)

theorem poissonCounts_pairCountBox (rate : α → ℝ≥0) (t : ℝ≥0) (x z : α) (hxz : x ≠ z)
    (U V W : Set ℕ) :
    poissonCountsLaw rate t (pairCountBox x z U V W) =
      poissonMeasure (rate x * t) U * poissonMeasure (rate z * t) V *
        poissonCountsLaw (fun a : outsidePair x z => rate a) t
          (Set.univ.pi (fun _ => W)) := by
  let S : Finset α := {x, z}
  let A : Set (↑(S : Set α) → ℕ) :=
    Set.univ.pi (fun a => if (a : α) = x then U else V)
  let B : Set (↥((S : Set α)ᶜ) → ℕ) := Set.univ.pi (fun _ => W)
  have hA : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun a _ => by
    split_ifs <;> exact (Set.to_countable _).measurableSet)
  have hB : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => (Set.to_countable W).measurableSet)
  have he : pairCountBox x z U V W =
      (S : Set α).restrict ⁻¹' A ∩ (S : Set α)ᶜ.restrict ⁻¹' B := by
    ext c
    simp only [pairCountBox, A, B, Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, forall_const, Set.restrict_apply, Set.mem_setOf_eq]
    change (c x ∈ U ∧ c z ∈ V ∧ ∀ a, a ≠ x → a ≠ z → c a ∈ W) ↔
      (∀ a : (S : Set α), c a ∈ (if (a : α) = x then U else V)) ∧
      (∀ a : ↥((S : Set α)ᶜ), c a ∈ W)
    constructor
    · rintro ⟨hx, hz, hr⟩
      constructor
      · intro a
        have ha : (a : α) = x ∨ (a : α) = z := by simpa [S] using a.property
        rcases ha with ha | ha
        · simpa [ha] using hx
        · simpa [ha, Ne.symm hxz] using hz
      · intro a
        have ha : (a : α) ≠ x ∧ (a : α) ≠ z := by simpa [S] using a.property
        exact hr a ha.1 ha.2
    · rintro ⟨ha, hb⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa using ha ⟨x, by simp [S]⟩
      · simpa [Ne.symm hxz] using ha ⟨z, by simp [S]⟩
      · intro a hax haz
        exact hb ⟨a, by simp [S, hax, haz]⟩
  rw [he, poissonCountsLaw, infinitePi_restrict_inter _ (S : Set α) A B hA hB]
  have hfirst : Measure.infinitePi (fun a : (S : Set α) => poissonMeasure (rate a * t)) A =
      poissonMeasure (rate x * t) U * poissonMeasure (rate z * t) V := by
    rw [← Measure.infinitePi_map_restrict' (fun a => poissonMeasure (rate a * t)) (I := (S : Set α)),
      Measure.map_apply (measurable_restrict (S : Set α)) hA]
    have ha : (S : Set α).restrict ⁻¹' A =
        Set.pi (S : Set α) (fun a => if a = x then U else V) := by
      ext c
      simp [A, Set.mem_pi, Set.restrict_apply]
    rw [ha, Measure.infinitePi_pi _ (fun _ _ => by
      split_ifs <;> exact (Set.to_countable _).measurableSet)]
    simp [S, hxz, Ne.symm hxz]
  rw [hfirst]
  have hs : (S : Set α)ᶜ = outsidePair x z := by
    ext a
    simp [S, outsidePair]
  dsimp only [B]
  rw [hs]
  rfl

theorem poissonMeasure_zero (r : ℝ≥0) :
    poissonMeasure r {0} = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (poissonPMFReal r 0) = _
  simp [poissonPMFReal]

theorem poissonMeasure_atLeast (r : ℝ≥0) (k : ℕ) :
    poissonMeasure r {n : ℕ | k ≤ n} = 1 - ENNReal.ofReal (collisionPhi k r) := by
  have he : {n : ℕ | k ≤ n} = {n : ℕ | n < k}ᶜ := by ext n; simp
  have hb : MeasurableSet {n : ℕ | n < k} := (Set.to_countable _).measurableSet
  rw [he, measure_compl hb (measure_ne_top _ _), measure_univ, poissonMeasure_below]

theorem pairWinnerCollision_probability (rate : α → ℝ≥0) (t : ℝ≥0) (k : ℕ)
    (x z : α) (hxz : x ≠ z) :
    poissonCountsLaw rate t (pairWinnerCollision k x z) =
      (1 - ENNReal.ofReal (collisionPhi k ((rate x : ℝ) * t))) *
        ENNReal.ofReal (Real.exp (-((rate z : ℝ) * t))) *
        poissonCountsLaw (fun a : outsidePair x z => rate a) t (poissonNoCollision k) := by
  have he : pairWinnerCollision k x z =
      pairCountBox x z {n | k ≤ n} {0} {n | n < k} := by ext c; rfl
  rw [he, poissonCounts_pairCountBox rate t x z hxz, poissonMeasure_atLeast, poissonMeasure_zero]
  have hpi : (Set.univ.pi (fun _ : outsidePair x z => {n : ℕ | n < k})) =
      poissonNoCollision k := by ext c; simp [poissonNoCollision]
  rw [hpi]
  simp only [NNReal.coe_mul]

theorem pairAbsentCollision_probability (rate : α → ℝ≥0) (t : ℝ≥0) {k : ℕ}
    (hk : 0 < k) (x z : α) (hxz : x ≠ z) :
    poissonCountsLaw rate t (pairAbsentCollision k x z) =
      ENNReal.ofReal (Real.exp (-(((rate x : ℝ) + rate z) * t))) *
        (1 - poissonCountsLaw (fun a : outsidePair x z => rate a) t (poissonNoCollision k)) := by
  let A := pairCountBox x z {0} {0} Set.univ
  let B := pairCountBox x z {0} {0} {n | n < k}
  have hBA : B ⊆ A := fun c hc => ⟨hc.1, hc.2.1, fun _ _ _ => trivial⟩
  have he : pairAbsentCollision k x z = A \ B := by
    ext c
    simp only [pairAbsentCollision, pairCountBox, A, B, Set.mem_diff, Set.mem_setOf_eq,
      Set.mem_singleton_iff, Set.mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨hx, hz, a, ha⟩
      refine ⟨⟨hx, hz⟩, ?_⟩
      rintro ⟨_, _, hr⟩
      have hax : a ≠ x := by intro h; subst a; omega
      have haz : a ≠ z := by intro h; subst a; omega
      exact (Nat.not_le.mpr (hr a hax haz)) ha
    · rintro ⟨⟨hx, hz⟩, hnot⟩
      refine ⟨hx, hz, ?_⟩
      by_contra! h
      exact hnot ⟨hx, hz, fun a _ _ => h a⟩
  rw [he, measure_diff hBA (measurableSet_pairCountBox x z {0} {0} {n | n < k}).nullMeasurableSet (measure_ne_top _ _)]
  dsimp only [A, B]
  rw [poissonCounts_pairCountBox rate t x z hxz, poissonCounts_pairCountBox rate t x z hxz]
  have huniv : (Set.univ.pi (fun _ : outsidePair x z => (Set.univ : Set ℕ))) = Set.univ := by
    ext c
    simp
  rw [huniv, measure_univ, mul_one]
  have hfinite : poissonMeasure (rate x * t) {0} * poissonMeasure (rate z * t) {0} ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hfactor : (poissonMeasure (rate x * t) {0} * poissonMeasure (rate z * t) {0}) *
      (1 - poissonCountsLaw (fun a : outsidePair x z => rate a) t
        (Set.univ.pi (fun _ => {n : ℕ | n < k}))) =
      poissonMeasure (rate x * t) {0} * poissonMeasure (rate z * t) {0} -
        poissonMeasure (rate x * t) {0} * poissonMeasure (rate z * t) {0} *
          poissonCountsLaw (fun a : outsidePair x z => rate a) t
            (Set.univ.pi (fun _ => {n : ℕ | n < k})) := by
    rw [ENNReal.mul_sub (fun _ _ => hfinite), mul_one]
  rw [← hfactor]
  have hcoef : poissonMeasure (rate x * t) {0} * poissonMeasure (rate z * t) {0} =
      ENNReal.ofReal (Real.exp (-(((rate x : ℝ) + rate z) * t))) := by
    rw [poissonMeasure_zero, poissonMeasure_zero,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hpi : (Set.univ.pi (fun _ : outsidePair x z => {n : ℕ | n < k})) =
      poissonNoCollision k := by ext c; simp [poissonNoCollision]
  rw [hcoef, hpi]

end ProbabilityPowering

import ProbabilityPowering.ClockIncrements

set_option autoImplicit false

/-! # Independent Poisson increments on arbitrary ordered time grids -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

def clockGridIncrement (t : ℕ → ℝ≥0) (n : ℕ) (ξ : ℕ → ℝ) : ℕ :=
  arrivalNumber (t (n + 1)) ξ - arrivalNumber (t n) ξ

theorem measurable_clockGridIncrement (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (clockGridIncrement t n) :=
  (measurable_arrivalNumber (t (n + 1))).sub (measurable_arrivalNumber (t n))

theorem clockGridIncrement_eq (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    clockGridIncrement t n = clockIncrement (t n) ((t (n + 1) - t n : ℝ≥0) : ℝ) := by
  have he : (t n : ℝ) + (↑(t (n + 1) - t n) : ℝ) = t (n + 1) := by
    rw [← NNReal.coe_add, add_tsub_cancel_of_le (ht (Nat.le_succ n))]
  funext ξ
  simp only [clockGridIncrement, clockIncrement, he]

theorem exponentialClocks_gridIncrement_law (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    exponentialClocks.map (clockGridIncrement t n) =
      (poissonPMF (t (n + 1) - t n)).toMeasure := by
  rw [clockGridIncrement_eq t ht n, exponentialClocks_increment_law]

theorem exponentialClocks_gridIncrement_probability (t : ℕ → ℝ≥0) (ht : Monotone t) (n c : ℕ) :
    exponentialClocks {ξ | clockGridIncrement t n ξ = c} = poissonPMF (t (n + 1) - t n) c := by
  have h := congrArg (fun μ : Measure ℕ => μ {c}) (exponentialClocks_gridIncrement_law t ht n)
  dsimp only at h
  rw [Measure.map_apply (measurable_clockGridIncrement t n) (measurableSet_singleton c),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)] at h
  exact h

theorem clockGridPrefix_indep_next (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    IndepFun (fun ξ => fun i : Fin n => clockGridIncrement t i ξ)
      (clockGridIncrement t n) exponentialClocks := by
  let s : Fin (n + 1) → ℝ≥0 := fun i => t i
  have hs : ∀ i, s i ≤ t n := fun i => ht (by have := i.isLt; omega)
  let f : (Fin (n + 1) → ℕ) → Fin n → ℕ := fun c i => c i.succ - c i.castSucc
  have hf : Measurable f := measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply i.succ).sub (measurable_pi_apply i.castSucc))
  rw [clockGridIncrement_eq t ht n]
  exact (pastCounts_indep_clockIncrement s (t n) (t (n + 1) - t n) hs).comp hf measurable_id

theorem exponentialClocks_grid_prefix_probability (t : ℕ → ℝ≥0) (ht : Monotone t)
    (n : ℕ) (c : Fin n → ℕ) :
    exponentialClocks {ξ | (fun i : Fin n => clockGridIncrement t i ξ) = c} =
      ∏ i : Fin n, poissonPMF (t (i + 1) - t i) (c i) := by
  induction n with
  | zero =>
    have he : {ξ | (fun i : Fin 0 => clockGridIncrement t i ξ) = c} = univ := by
      ext ξ
      simp only [mem_setOf_eq, mem_univ, iff_true]
      funext i
      exact Fin.elim0 i
    rw [he, measure_univ]
    simp
  | succ n ih =>
    let c0 : Fin n → ℕ := fun i => c i.castSucc
    have he : {ξ | (fun i : Fin (n + 1) => clockGridIncrement t i ξ) = c} =
        (fun ξ => fun i : Fin n => clockGridIncrement t i ξ) ⁻¹' {c0} ∩
          (clockGridIncrement t n) ⁻¹' {c (Fin.last n)} := by
      ext ξ
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact ⟨funext (fun i => congrFun h i.castSucc), congrFun h (Fin.last n)⟩
      · rintro ⟨h0, hn⟩
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hn
        · exact congrFun h0 j
    rw [he, (clockGridPrefix_indep_next t ht n).measure_inter_preimage_eq_mul
      {c0} {c (Fin.last n)} (measurableSet_singleton c0) (measurableSet_singleton _)]
    change exponentialClocks {ξ | (fun i : Fin n => clockGridIncrement t i ξ) = c0} *
      exponentialClocks {ξ | clockGridIncrement t n ξ = c (Fin.last n)} = _
    rw [ih c0, exponentialClocks_gridIncrement_probability t ht n, Fin.prod_univ_castSucc]
    rfl

theorem exponentialClocks_grid_prefix_law (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    exponentialClocks.map (fun ξ => fun i : Fin n => clockGridIncrement t i ξ) =
      Measure.pi (fun i : Fin n => (poissonPMF (t (i + 1) - t i)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply (measurable_pi_lambda _ (fun i : Fin n => measurable_clockGridIncrement t i))
    (measurableSet_singleton c), Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact exponentialClocks_grid_prefix_probability t ht n c

theorem infinitePi_prefix_law {β : Type*} [MeasurableSpace β]
    (μ : ℕ → Measure β) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :
    (Measure.infinitePi μ).map (fun ω (i : Fin n) => ω i) =
      Measure.pi (fun i : Fin n => μ i) := by
  have hi := (iIndepFun_infinitePi (P := μ) (X := fun _ => id)
    (fun _ => measurable_id)).precomp
      (show Function.Injective (fun i : Fin n => (i : ℕ)) from Fin.val_injective)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i : Fin n => measurable_pi_apply (i : ℕ))).mp hi]
  simp only [Measure.infinitePi_map_eval, Measure.infinitePi_eq_pi]

theorem eq_infinitePi_of_prefix_law {β : Type*} [MeasurableSpace β]
    (μ : Measure (ℕ → β)) (ν : ℕ → Measure β) [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ n, μ.map (fun ω (i : Fin n) => ω i) = Measure.pi (fun i : Fin n => ν i)) :
    μ = Measure.infinitePi ν := by
  apply Measure.eq_infinitePi
  intro s B hB
  let N := s.sup id + 1
  have hN : ∀ i ∈ s, i < N := by
    intro i hi
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
    dsimp [N]
    omega
  let E : Set (Fin N → β) := {v | ∀ i : Fin N, (i : ℕ) ∈ s → v i ∈ B i}
  have hE : MeasurableSet E := by
    have heE : E = ⋂ i : Fin N, ⋂ _ : (i : ℕ) ∈ s, {v | v i ∈ B i} := by
      ext v
      simp only [E, mem_setOf_eq, mem_iInter]
    rw [heE]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro hi
    exact (hB i).preimage (measurable_pi_apply i)
  have he : Set.pi (s : Set ℕ) B = (fun ω (i : Fin N) => ω i) ⁻¹' E := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, mem_preimage, E, mem_setOf_eq]
    constructor
    · intro h i hi
      exact h i hi
    · intro h i hi
      exact h ⟨i, hN i hi⟩ hi
  have hm : Measurable (fun ω : ℕ → β => fun i : Fin N => ω i) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (i : ℕ))
  calc
    _ = (μ.map (fun ω (i : Fin N) => ω i)) E := by rw [Measure.map_apply hm hE, he]
    _ = ((Measure.infinitePi ν).map (fun ω (i : Fin N) => ω i)) E := by
      rw [hμ, infinitePi_prefix_law]
    _ = (Measure.infinitePi ν) (Set.pi (s : Set ℕ) B) := by rw [Measure.map_apply hm hE, he]
    _ = _ := Measure.infinitePi_pi _ (fun i _ => hB i)

theorem exponentialClocks_grid_law (t : ℕ → ℝ≥0) (ht : Monotone t) :
    exponentialClocks.map (fun ξ n => clockGridIncrement t n ξ) =
      Measure.infinitePi (fun n => (poissonPMF (t (n + 1) - t n)).toMeasure) := by
  apply eq_infinitePi_of_prefix_law
  intro n
  rw [Measure.map_map (measurable_pi_lambda _ (fun i : Fin n => measurable_pi_apply (i : ℕ)))
    (measurable_pi_lambda _ (fun r => measurable_clockGridIncrement t r))]
  exact exponentialClocks_grid_prefix_law t ht n

theorem clockGridIncrements_independent (t : ℕ → ℝ≥0) (ht : Monotone t) :
    iIndepFun (clockGridIncrement t) exponentialClocks := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_clockGridIncrement t n)).mpr
  simp only [exponentialClocks_gridIncrement_law t ht]
  exact exponentialClocks_grid_law t ht

end ProbabilityPowering

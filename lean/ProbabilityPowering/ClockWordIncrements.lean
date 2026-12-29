import ProbabilityPowering.StreamChunks

set_option autoImplicit false

/-! # Joint Poisson word laws for consecutive intervals of the original oracle -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance clockWordIncrementsListMeasurable : MeasurableSpace (List α) := ⊤

omit [Countable α] in
theorem clockedOracle_gridWords_probability (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (w : ℕ → List α) (n : ℕ) :
    clockedOracleLaw p {z | ∀ i < n, clockGridWord t i z = w i} =
      ∏ i ∈ Finset.range n, poissonWordLaw p (t (i + 1) - t i) (w i) := by
  have hξ : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  have he : {z | ∀ i < n, clockGridWord t i z = w i} =ᵐ[clockedOracleLaw p]
      prefixEvent (wordPrefix w n) ×ˢ
        {ξ | ∀ i < n, clockGridIncrement t i ξ = (w i).length} := by
    apply eventuallyEq_set.mpr
    filter_upwards [hξ] with z hz
    exact clockGridWords_eq_iff t ht ht0 hz w n
  have hC : exponentialClocks {ξ | ∀ i < n, clockGridIncrement t i ξ = (w i).length} =
      ∏ i ∈ Finset.range n, poissonPMF (t (i + 1) - t i) (w i).length := by
    have heC : {ξ | ∀ i < n, clockGridIncrement t i ξ = (w i).length} =
        {ξ | (fun i : Fin n => clockGridIncrement t i ξ) = fun i : Fin n => (w i).length} := by
      ext ξ
      simp only [mem_setOf_eq, funext_iff]
      exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩
    rw [heC, exponentialClocks_grid_prefix_probability t ht n]
    exact Fin.prod_univ_eq_prod_range
      (fun i => poissonPMF (t (i + 1) - t i) (w i).length) n
  rw [measure_congr he, clockedOracleLaw, Measure.prod_prod,
    iidStream_prefixEvent, wordPrefix_weight, hC, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [poissonWordLaw_apply, mul_comm]

omit [Countable α] in
theorem clockedOracle_gridWord_prefix_probability (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) (v : Fin n → List α) :
    clockedOracleLaw p {z | (fun i : Fin n => clockGridWord t i z) = v} =
      ∏ i : Fin n, poissonWordLaw p (t (i + 1) - t i) (v i) := by
  let w : ℕ → List α := fun i => if hi : i < n then v ⟨i, hi⟩ else []
  have he : {z | ∀ i < n, clockGridWord t i z = w i} =
      {z | (fun i : Fin n => clockGridWord t i z) = v} := by
    ext z
    simp only [mem_setOf_eq, funext_iff]
    constructor
    · intro h i
      simpa only [w, dif_pos i.isLt] using h i i.isLt
    · intro h i hi
      simpa only [w, dif_pos hi] using h ⟨i, hi⟩
  calc
    _ = ∏ i ∈ Finset.range n, poissonWordLaw p (t (i + 1) - t i) (w i) := by
      rw [← he]
      exact clockedOracle_gridWords_probability p t ht ht0 w n
    _ = ∏ i : Fin n, poissonWordLaw p (t (i + 1) - t i) (w i) :=
      (Fin.prod_univ_eq_prod_range _ n).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [w, dif_pos i.isLt]

theorem clockedOracle_gridWord_prefix_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) :
    (clockedOracleLaw p).map (fun z => fun i : Fin n => clockGridWord t i z) =
      Measure.pi (fun i : Fin n => (poissonWordLaw p (t (i + 1) - t i)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (measurable_pi_lambda _ (fun i : Fin n => measurable_clockGridWord t i))
    (measurableSet_singleton v), Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact clockedOracle_gridWord_prefix_probability p t ht ht0 n v

theorem clockedOracle_gridWords_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    (clockedOracleLaw p).map (fun z n => clockGridWord t n z) =
      Measure.infinitePi (fun n => (poissonWordLaw p (t (n + 1) - t n)).toMeasure) := by
  apply eq_infinitePi_of_prefix_law
  intro n
  rw [Measure.map_map (measurable_pi_lambda _ (fun i : Fin n => measurable_pi_apply (i : ℕ)))
    (measurable_pi_lambda _ (fun i => measurable_clockGridWord t i))]
  exact clockedOracle_gridWord_prefix_law p t ht ht0 n

theorem clockedOracle_gridWord_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) :
    (clockedOracleLaw p).map (clockGridWord t n) =
      (poissonWordLaw p (t (n + 1) - t n)).toMeasure := by
  have h := congrArg (fun μ : Measure (ℕ → List α) => μ.map (fun w => w n))
    (clockedOracle_gridWords_law p t ht ht0)
  dsimp only at h
  rw [Measure.map_map (measurable_pi_apply n)
    (measurable_pi_lambda _ (fun i => measurable_clockGridWord t i)),
    Measure.infinitePi_map_eval] at h
  exact h

theorem clockGridWords_independent (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    iIndepFun (clockGridWord t) (clockedOracleLaw p) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_clockGridWord t n)).mpr
  simp only [clockedOracle_gridWord_law p t ht ht0]
  exact clockedOracle_gridWords_law p t ht ht0

end ProbabilityPowering

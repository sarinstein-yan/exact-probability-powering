import ProbabilityPowering.BinaryWalkDirichlet

set_option autoImplicit false

/-! # Actual absorption probabilities and their first-step equation -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

theorem binaryWalk_ae_terminates (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    ∀ᵐ ω ∂iidStream p, binaryWalkTime L i ω ≠ ⊤ := by
  have h := ae_lt_top (measurable_stoppingTimeENNReal (binaryWalkTime_isStoppingTime L i))
    (binaryWalkMean_finite p L i)
  filter_upwards [h] with ω hω
  intro he
  simp [he] at hω

theorem binaryWalkTail_tendsto_zero (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    Tendsto (binaryWalkTail p L i) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (by rw [← binaryWalkMean_eq_tsum_tail]; exact binaryWalkMean_finite p L i)

def binaryWalkUpperEvent (L : ℕ) (i : Fin (L + 1)) (n : ℕ) : Set (ℕ → Fin 2) :=
  {ω | binaryWalkPosition L i ω n = Fin.last L}

def binaryWalkHitUpper (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) : ℝ≥0∞ :=
  iidStream p (⋃ n, binaryWalkUpperEvent L i n)

theorem binaryWalkUpperEvent_mono (L : ℕ) (i : Fin (L + 1)) :
    Monotone (binaryWalkUpperEvent L i) := by
  intro n m hnm ω hω
  have hb : binaryWalkBoundary L (binaryWalkPosition L i ω n) := by
    rw [hω]; exact Or.inr rfl
  exact (binaryWalkPosition_absorbing L i ω hnm hb).trans hω

theorem measurableSet_binaryWalkUpperEvent (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    MeasurableSet (binaryWalkUpperEvent L i n) :=
  (measurable_binaryWalkPosition L i n) (measurableSet_singleton _)

theorem binaryWalkUpperEvent_probability (p : PMF (Fin 2)) (L : ℕ)
    (i : Fin (L + 1)) (n : ℕ) :
    iidStream p (binaryWalkUpperEvent L i n) = binaryWalkLaw p L i n (Fin.last L) := by
  rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← binaryWalkLaw_actual, Measure.map_apply (measurable_binaryWalkPosition L i n)
      (measurableSet_singleton _)]
  rfl

theorem binaryWalkUpperEvent_tendsto (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    Tendsto (fun n => binaryWalkLaw p L i n (Fin.last L)) atTop
      (𝓝 (binaryWalkHitUpper p L i)) := by
  have h := tendsto_measure_iUnion_atTop (μ := iidStream p) (binaryWalkUpperEvent_mono L i)
  simpa only [Function.comp_def, binaryWalkHitUpper, binaryWalkUpperEvent_probability] using h

theorem binaryWalkHitUpper_le_one (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkHitUpper p L i ≤ 1 := prob_le_one

theorem binaryWalkHitUpper_ne_top (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkHitUpper p L i ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (binaryWalkHitUpper_le_one p L i)

theorem binaryWalkHitUpper_first_step (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkHitUpper p L i =
      p 0 * binaryWalkHitUpper p L (binaryWalkStep L i 0) +
      p 1 * binaryWalkHitUpper p L (binaryWalkStep L i 1) := by
  have he (n : ℕ) : binaryWalkLaw p L i (n + 1) (Fin.last L) =
      p 0 * binaryWalkLaw p L (binaryWalkStep L i 0) n (Fin.last L) +
      p 1 * binaryWalkLaw p L (binaryWalkStep L i 1) n (Fin.last L) := by
    rw [binaryWalkLaw_succ, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  have hleft := (binaryWalkUpperEvent_tendsto p L i).comp (tendsto_add_atTop_nat 1)
  have hu := ENNReal.Tendsto.const_mul
    (binaryWalkUpperEvent_tendsto p L (binaryWalkStep L i 0))
    (Or.inr (p.apply_ne_top 0))
  have hd := ENNReal.Tendsto.const_mul
    (binaryWalkUpperEvent_tendsto p L (binaryWalkStep L i 1))
    (Or.inr (p.apply_ne_top 1))
  have hright := hu.add hd
  apply tendsto_nhds_unique hleft
  simpa only [Function.comp_def, ← he] using hright

theorem binaryWalkHitUpper_real_first_step (p : PMF (Fin 2)) (L : ℕ)
    (i : Fin (L + 1)) :
    (binaryWalkHitUpper p L i).toReal =
      (p 0).toReal * (binaryWalkHitUpper p L (binaryWalkStep L i 0)).toReal +
      (p 1).toReal * (binaryWalkHitUpper p L (binaryWalkStep L i 1)).toReal := by
  have h := congrArg ENNReal.toReal (binaryWalkHitUpper_first_step p L i)
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top (p.apply_ne_top 0) (binaryWalkHitUpper_ne_top p L _))
    (ENNReal.mul_ne_top (p.apply_ne_top 1) (binaryWalkHitUpper_ne_top p L _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  exact h

theorem binaryWalkHitUpper_boundary (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) :
    binaryWalkHitUpper p L i = if i = Fin.last L then 1 else 0 := by
  have ht := binaryWalkUpperEvent_tendsto p L i
  simp only [binaryWalkLaw_boundary p L i hi, PMF.pure_apply] at ht
  simpa only [eq_comm] using tendsto_nhds_unique ht tendsto_const_nhds

theorem binaryWalkHitUpper_dirichlet (p : PMF (Fin 2)) (hp : p 0 ≠ 0) (L : ℕ)
    (h : Fin (L + 1) → ℝ)
    (hb : ∀ i, binaryWalkBoundary L i → h i = if i = Fin.last L then 1 else 0)
    (hh : ∀ i, ¬ binaryWalkBoundary L i →
      h i = (p 0).toReal * h (binaryWalkStep L i 0) +
        (p 1).toReal * h (binaryWalkStep L i 1)) :
    (fun i => (binaryWalkHitUpper p L i).toReal) = h := by
  apply binaryWalk_dirichlet_unique L (p 0).toReal (p 1).toReal
    (ENNReal.toReal_pos hp (p.apply_ne_top 0)) ENNReal.toReal_nonneg (binary_pmf_real_sum p)
  · intro i hi
    rw [binaryWalkHitUpper_boundary p L i hi, hb i hi]
    split_ifs <;> simp
  · intro i _; exact binaryWalkHitUpper_real_first_step p L i
  · exact hh

end ProbabilityPowering

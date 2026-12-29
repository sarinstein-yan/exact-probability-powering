import ProbabilityPowering.BinaryWalkEndpoints

set_option autoImplicit false

/-! # Exact powered sampling on a known binary alphabet

The returned label is an explicit measurable function of the IID oracle;
it is assigned a default only on the proved null nontermination event.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Classical ENNReal

theorem binaryWalkOutput_zero_iff (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) :
    binaryWalkOutput L i ω = 0 ↔ ω ∈ ⋃ n, binaryWalkUpperEvent L i n := by
  simp [binaryWalkOutput]

theorem binaryWalkOutput_zero_probability (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    iidStream p {ω | binaryWalkOutput L i ω = 0} = binaryWalkHitUpper p L i := by
  unfold binaryWalkHitUpper
  congr 1
  ext ω
  exact binaryWalkOutput_zero_iff L i ω

theorem binaryWalkHitUpper_zero_input (p : PMF (Fin 2)) (hp : p 0 = 0)
    (k : ℕ) (hk : 0 < k) : binaryWalkHitUpper p (2 * k) ⟨k, by omega⟩ = 0 := by
  rw [← binaryWalkOutput_zero_probability]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [iidStream_binaryWalk_zero_input p hp k hk] with ω hω
  simpa only [Set.mem_setOf_eq, hω.2] using (show (1 : Fin 2) ≠ 0 by decide)

theorem binaryWalkHitUpper_powered (p : PMF (Fin 2)) (k : ℕ) (hk : 0 < k) :
    binaryWalkHitUpper p (2 * k) ⟨k, by omega⟩ = powered p k hk 0 := by
  apply (ENNReal.toReal_eq_toReal_iff' (binaryWalkHitUpper_ne_top p (2 * k) _)
    ((powered p k hk).apply_ne_top 0)).mp
  change (binaryWalkHitUpper p (2 * k) ⟨k, by omega⟩).toReal = mass (powered p k hk) 0
  rw [powered_mass, realPowerSum_eq_tsum, tsum_fintype, Fin.sum_univ_two]
  simp only [mass]
  by_cases hp0 : p 0 = 0
  · rw [binaryWalkHitUpper_zero_input p hp0 k hk, ENNReal.toReal_zero,
      hp0, ENNReal.toReal_zero, zero_pow (by omega : k ≠ 0), zero_div]
  · by_cases hp : (p 0).toReal = 1 / 2
    · have hp1 : (p 1).toReal = 1 / 2 := by have hs := binary_pmf_real_sum p; linarith
      rw [binaryWalkHitUpper_fair_from_zero p hp k hk, hp, hp1]
      have hn : (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
      norm_num
    · exact binaryWalkHitUpper_biased_from_zero p hp0 hp k hk

theorem binaryWalkOutput_law (p : PMF (Fin 2)) (k : ℕ) (hk : 0 < k) :
    (iidStream p).map (binaryWalkOutput (2 * k) ⟨k, by omega⟩) =
      (powered p k hk).toMeasure := by
  let f := binaryWalkOutput (2 * k) ⟨k, by omega⟩
  have hf : Measurable f := measurable_binaryWalkOutput _ _
  have h0 : iidStream p {ω | f ω = 0} = powered p k hk 0 := by
    rw [binaryWalkOutput_zero_probability, binaryWalkHitUpper_powered]
  have he : {ω | f ω = 1} = {ω | f ω = 0}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
    have h := (f ω).isLt
    omega
  have h1 : iidStream p {ω | f ω = 1} = powered p k hk 1 := by
    have hm : MeasurableSet {ω | f ω = 0} := hf (measurableSet_singleton 0)
    rw [he, prob_compl_eq_one_sub hm, h0]
    have hs := binary_pmf_sum (powered p k hk)
    rw [← hs, ENNReal.add_sub_cancel_left ((powered p k hk).apply_ne_top 0)]
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply hf (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl
  · exact h0
  · exact h1

theorem binaryWalkTime_real_integrable (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    Integrable (fun ω => (ENat.toENNReal (binaryWalkTime L i ω)).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal (binaryWalkTime_isStoppingTime L i)).aemeasurable
    (binaryWalkMean_finite p L i)

theorem binaryWalkMean_eq_integral (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    (binaryWalkMean p L i).toReal =
      ∫ ω, (ENat.toENNReal (binaryWalkTime L i ω)).toReal ∂iidStream p := by
  symm
  apply integral_toReal
  · exact (measurable_stoppingTimeENNReal (binaryWalkTime_isStoppingTime L i)).aemeasurable
  · exact ae_lt_top (measurable_stoppingTimeENNReal (binaryWalkTime_isStoppingTime L i))
      (binaryWalkMean_finite p L i)

theorem binaryWalk_fair_mean_signed (p : PMF (Fin 2)) (hp : (p 0).toReal = 1 / 2)
    (k : ℕ) (i : Fin (2 * k + 1)) :
    (binaryWalkMean p (2 * k) i).toReal = (k : ℝ) ^ 2 - ((i.val : ℝ) - k) ^ 2 := by
  rw [binaryWalk_fair_mean p hp]
  simp only [binaryWalkFairPotential, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem binaryWalk_fair_oracle_cost (p : PMF (Fin 2)) (hp : (p 0).toReal = 1 / 2)
    (k : ℕ) :
    (∫ ω, (ENat.toENNReal (binaryWalkTime (2 * k) ⟨k, by omega⟩ ω)).toReal ∂iidStream p) =
      (k : ℝ) ^ 2 := by
  rw [← binaryWalkMean_eq_integral]
  exact binaryWalk_fair_mean_from_zero p hp k

theorem binaryWalk_exact_sampler (p : PMF (Fin 2)) (k : ℕ) (hk : 0 < k) :
    (∀ᵐ ω ∂iidStream p, binaryWalkTime (2 * k) ⟨k, by omega⟩ ω ≠ ⊤) ∧
    (iidStream p).map (binaryWalkOutput (2 * k) ⟨k, by omega⟩) = (powered p k hk).toMeasure ∧
    (∀ ω n, binaryWalkTime (2 * k) ⟨k, by omega⟩ ω = (n : ℕ) →
      k ≤ (samples ω n).count (binaryWalkOutput (2 * k) ⟨k, by omega⟩ ω)) := by
  exact ⟨binaryWalk_ae_terminates p _ _, binaryWalkOutput_law p k hk,
    binaryWalkOutput_multiplicity k hk⟩

end ProbabilityPowering

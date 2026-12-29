import ProbabilityPowering.ClockMixture
import ProbabilityPowering.CFTPEvents

set_option autoImplicit false

/-!
# The finite label word observed by a Poisson clock

The construction reads the original IID labels up to the actual clock count.
Its distribution is the Poisson mixture of finite IID words. The empty-word
fallback at an infinite arrival count is confined to a null event.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*}

def poissonWordLaw (p : PMF α) (t : ℝ≥0) : PMF (List α) :=
  (poissonPMF t).bind (iidList p)

theorem poissonWordLaw_apply (p : PMF α) (t : ℝ≥0) (w : List α) :
    poissonWordLaw p t w = poissonPMF t w.length * wordWeight p w := by
  rw [poissonWordLaw, PMF.bind_apply, tsum_eq_single w.length]
  · simp [iidList_apply]
  · intro n hn
    simp [iidList_apply, Ne.symm hn]

def clockWord (t : ℝ) (z : (ℕ → α) × (ℕ → ℝ)) : List α :=
  samples z.1 (ENat.toNat (clockCount z.2 t))

theorem clockWord_of_count (t : ℝ) (z : (ℕ → α) × (ℕ → ℝ)) (n : ℕ)
    (hn : clockCount z.2 t = n) : clockWord t z = samples z.1 n := by
  rw [clockWord, hn]
  congr 1

theorem clockWord_eq_iff {t : ℝ} {z : (ℕ → α) × (ℕ → ℝ)}
    (hz : ValidClocks z.2) (w : List α) :
    clockWord t z = w ↔ z.1 ∈ prefixEvent w ∧ clockCount z.2 t = w.length := by
  obtain ⟨n, hn⟩ := clockCount_exists_eq hz t
  rw [clockWord_of_count t z n hn, mem_prefixEvent_iff]
  constructor
  · intro hw
    have hl : w.length = n := by simpa using (congrArg List.length hw).symm
    exact ⟨by simpa only [hl] using hw, by simpa only [hl] using hn⟩
  · rintro ⟨hw, hc⟩
    have he : (n : WithTop ℕ) = (w.length : WithTop ℕ) := hn.symm.trans hc
    have hl : n = w.length := by exact_mod_cast he
    simpa only [hl] using hw

theorem measurable_clockCount (t : ℝ) :
    @Measurable (ℕ → ℝ) ℕ∞ _ ENat.instMeasurableSpace (fun ξ => clockCount ξ t) := by
  apply ENat.measurable_iff.mpr
  exact fun n => measurableSet_clockCount_eq t n

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

theorem measurable_clockWord (t : ℝ) : Measurable (clockWord (α := α) t) := by
  have hn : Measurable (fun ξ => ENat.toNat (clockCount ξ t)) :=
    (measurable_of_countable ENat.toNat).comp (measurable_clockCount t)
  have hs : Measurable (fun z : (ℕ → α) × ℕ => samples z.1 z.2) :=
    measurable_from_prod_countable_left (fun n => measurable_samples_top n)
  exact hs.comp (measurable_fst.prodMk (hn.comp measurable_snd))

omit [Countable α] in
theorem clockedOracle_word_probability (p : PMF α) (t : ℝ≥0) (w : List α) :
    clockedOracleLaw p {z | clockWord t z = w} =
      poissonPMF t w.length * wordWeight p w := by
  have hclock : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  have he : {z | clockWord t z = w} =ᵐ[clockedOracleLaw p]
      prefixEvent w ×ˢ {ξ | clockCount ξ t = w.length} := by
    apply eventuallyEq_set.mpr
    filter_upwards [hclock] with z hz
    exact clockWord_eq_iff hz w
  rw [measure_congr he, clockedOracleLaw, Measure.prod_prod,
    iidStream_prefixEvent, exponentialClocks_count_mass, mul_comm]

theorem clockedOracle_word_law (p : PMF α) (t : ℝ≥0) :
    (clockedOracleLaw p).map (clockWord t) = (poissonWordLaw p t).toMeasure := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_clockWord t) (measurableSet_singleton w),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), poissonWordLaw_apply]
  exact clockedOracle_word_probability p t w

variable [DecidableEq α]

theorem clockedCollision_survival_word_law (p : PMF α) (k : ℕ) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} =
      (poissonWordLaw p t).toMeasure {w | ∀ a, w.count a < k} := by
  have he : {z | ENNReal.ofReal t < clockedCollisionTime k z} =ᵐ[clockedOracleLaw p]
      (clockWord t) ⁻¹' {w | ∀ a, w.count a < k} := by
    apply eventuallyEq_set.mpr
    filter_upwards [clockedCollision_ae_survives_iff p k t.coe_nonneg] with z hz
    obtain ⟨n, hn, hsurv⟩ := hz
    simpa only [Set.mem_preimage, Set.mem_setOf_eq, clockWord_of_count t z n hn] using hsurv
  rw [measure_congr he, ← Measure.map_apply (measurable_clockWord t)
    MeasurableSpace.measurableSet_top, clockedOracle_word_law]

end ProbabilityPowering

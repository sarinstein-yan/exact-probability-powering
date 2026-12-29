import ProbabilityPowering.GroupTrial
import ProbabilityPowering.PrefixDecoder
import ProbabilityPowering.RejectionTime

set_option autoImplicit false

/-!
# Exact early-abort group rejection on the original IID oracle

Trials restart immediately after their first mismatch, charging that draw,
or after k equal labels. The prefix decoder proves the full IID restart law;
the accepted output and total cost are then computed on that same oracle.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} {k : ℕ}

def GroupTrial (α : Type*) (k : ℕ) :=
  {w : List α // ∃ ω : ℕ → α, groupTrialWord k ω = w}

instance [Countable α] : Countable (GroupTrial α k) :=
  inferInstanceAs (Countable {w : List α // ∃ ω : ℕ → α, groupTrialWord k ω = w})

instance : MeasurableSpace (GroupTrial α k) := ⊤
instance : MeasurableSingletonClass (GroupTrial α k) := ⟨fun _ => trivial⟩

theorem groupTrial_length_pos (hk : 0 < k) (b : GroupTrial α k) : 0 < b.val.length := by
  obtain ⟨ω, hω⟩ := b.property
  rw [← hω]
  simpa only [groupTrialWord, samples_length] using groupTrialCalls_pos hk ω

def groupTrialWinner (hk : 0 < k) (b : GroupTrial α k) : α :=
  b.val[0]'(groupTrial_length_pos hk b)

def groupTrialAccept : Set (GroupTrial α k) :=
  {b | ∃ a, b.val = List.replicate k a}

def groupTrialDecoder (hk : 0 < k) : PrefixDecoder α (GroupTrial α k) where
  word := Subtype.val
  read := fun ω => ⟨groupTrialWord k ω, ω, rfl⟩
  read_prefix := by
    intro ω
    apply (mem_prefixEvent_iff ω _).mpr
    simp [groupTrialWord]
  read_of_prefix := by
    intro ω b hb
    apply Subtype.ext
    obtain ⟨η, hη⟩ := b.property
    change groupTrialWord k ω = b.val
    rw [← hη] at hb ⊢
    exact groupTrialWord_eq_of_prefix hk ω η hb

theorem groupTrialWinner_of_replicate (hk : 0 < k) (b : GroupTrial α k) (a : α)
    (h : b.val = List.replicate k a) : groupTrialWinner hk b = a := by
  simp only [groupTrialWinner, h, List.getElem_replicate]

theorem groupTrial_accept_winner_iff (hk : 0 < k) (b : GroupTrial α k) (a : α) :
    b ∈ groupTrialAccept ∧ groupTrialWinner hk b = a ↔ b.val = List.replicate k a := by
  constructor
  · rintro ⟨⟨y, hy⟩, ha⟩
    have he : y = a := (groupTrialWinner_of_replicate hk b y hy).symm.trans ha
    simpa only [he] using hy
  · intro h
    exact ⟨⟨a, h⟩, groupTrialWinner_of_replicate hk b a h⟩

theorem groupTrial_read_accept_iff (hk : 0 < k) (ω : ℕ → α) :
    (groupTrialDecoder hk).read ω ∈ groupTrialAccept ↔ groupConstantPrefix k ω := by
  change (∃ a, groupTrialWord k ω = List.replicate k a) ↔ _
  simp_rw [groupTrialWord_eq_replicate hk]
  simpa only [Set.mem_iUnion] using (groupConstantPrefix_iff_union hk ω).symm

def groupOracleTrials (hk : 0 < k) (ω : ℕ → α) : WithTop ℕ :=
  rejectionTime groupTrialAccept ((groupTrialDecoder hk).decode ω)

def groupOracleOutput (hk : 0 < k) (ω : ℕ → α) : α :=
  groupTrialWinner hk (rejectionSelected groupTrialAccept ((groupTrialDecoder hk).decode ω))

def groupOracleCalls (hk : 0 < k) (ω : ℕ → α) : ℝ≥0∞ :=
  stoppedCost (fun b : GroupTrial α k => (b.val.length : ℝ≥0∞))
    (rejectionTime groupTrialAccept) ((groupTrialDecoder hk).decode ω)

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem groupTrial_acceptance_probability (p : PMF α) (hk : 0 < k) :
    ((groupTrialDecoder hk).law p).toMeasure groupTrialAccept = powerSum p k := by
  rw [← (groupTrialDecoder hk).read_law p,
    Measure.map_apply (groupTrialDecoder hk).measurable_read MeasurableSpace.measurableSet_top]
  have he : (groupTrialDecoder hk).read ⁻¹' groupTrialAccept =
      {ω : ℕ → α | groupConstantPrefix k ω} := by
    ext ω
    exact groupTrial_read_accept_iff hk ω
  rw [he, iidStream_groupConstantPrefix p hk]

theorem groupTrial_accept_label_probability (p : PMF α) (hk : 0 < k) (a : α) :
    ((groupTrialDecoder hk).law p).toMeasure
      (groupTrialAccept ∩ {b | groupTrialWinner hk b = a}) = p a ^ k := by
  rw [← (groupTrialDecoder hk).read_law p,
    Measure.map_apply (groupTrialDecoder hk).measurable_read MeasurableSpace.measurableSet_top]
  have he : (groupTrialDecoder hk).read ⁻¹'
      (groupTrialAccept ∩ {b | groupTrialWinner hk b = a}) =
      {ω : ℕ → α | groupTrialWord k ω = List.replicate k a} := by
    ext ω
    exact groupTrial_accept_winner_iff hk ((groupTrialDecoder hk).read ω) a
  rw [he, iidStream_group_accept_label p hk]

theorem groupTrial_mean_calls (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ b : GroupTrial α k, (b.val.length : ℝ≥0∞)
      ∂((groupTrialDecoder (by omega)).law p).toMeasure) =
      2 + ∑ j ∈ Finset.range (k - 2), powerSum p (j + 2) := by
  rw [← (groupTrialDecoder (show 0 < k by omega)).read_law p,
    lintegral_map (measurable_of_countable _) (groupTrialDecoder _).measurable_read]
  simpa only [groupTrialDecoder, groupTrialWord, samples_length] using
    iidStream_groupTrialCalls_mean p hk

theorem iidStream_ae_groupOracleTrials_finite (p : PMF α) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, groupOracleTrials hk ω ≠ ⊤ := by
  have hs : ((groupTrialDecoder hk).law p).toMeasure groupTrialAccept ≠ 0 := by
    rw [groupTrial_acceptance_probability p hk]
    exact powerSum_ne_zero p k
  have h := iidStream_ae_rejection_finite ((groupTrialDecoder hk).law p) groupTrialAccept hs
  rw [← (groupTrialDecoder hk).decode_law p] at h
  exact ae_of_ae_map (groupTrialDecoder hk).measurable_decode.aemeasurable h

theorem groupOracleOutput_probability (p : PMF α) (hk : 0 < k) (a : α) :
    iidStream p {ω | groupOracleOutput hk ω = a} = p a ^ k / powerSum p k := by
  let D := groupTrialDecoder (α := α) hk
  have hm : MeasurableSet {σ : ℕ → GroupTrial α k |
      groupTrialWinner hk (rejectionSelected groupTrialAccept σ) = a} :=
    (measurableSet_singleton a).preimage
      ((measurable_of_countable (groupTrialWinner hk)).comp
        (measurable_rejectionSelected groupTrialAccept))
  change iidStream p (D.decode ⁻¹' {σ : ℕ → GroupTrial α k |
    groupTrialWinner hk (rejectionSelected groupTrialAccept σ) = a}) = _
  rw [← Measure.map_apply D.measurable_decode hm, D.decode_law]
  have hs : (D.law p).toMeasure groupTrialAccept ≠ 0 := by
    rw [groupTrial_acceptance_probability p hk]
    exact powerSum_ne_zero p k
  have h := iidStream_rejectionSelected_probability (D.law p) groupTrialAccept
    {b | groupTrialWinner hk b = a} hs
  rw [groupTrial_accept_label_probability p hk a, groupTrial_acceptance_probability p hk] at h
  exact h

/-- Equation groupcost, on the actual source stream and charging all failed trials. -/
theorem groupOracleCalls_mean (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, groupOracleCalls (show 0 < k by omega) ω ∂iidStream p) =
      (2 + ∑ j ∈ Finset.range (k - 2), powerSum p (j + 2)) / powerSum p k := by
  let D := groupTrialDecoder (α := α) (show 0 < k by omega)
  have hm := measurable_stoppedCost (fun b : GroupTrial α k => (b.val.length : ℝ≥0∞))
    (rejectionTime_isStoppingTime (groupTrialAccept (α := α) (k := k)))
  change (∫⁻ ω, stoppedCost _ _ (D.decode ω) ∂iidStream p) = _
  rw [← lintegral_map hm D.measurable_decode, D.decode_law,
    iidStream_rejection_totalCost, groupTrial_mean_calls p hk,
    groupTrial_acceptance_probability p (show 0 < k by omega)]

theorem measurable_groupOracleOutput (hk : 0 < k) :
    Measurable (groupOracleOutput (α := α) hk) :=
  (measurable_of_countable (groupTrialWinner hk)).comp
    ((measurable_rejectionSelected groupTrialAccept).comp
      (groupTrialDecoder hk).measurable_decode)

theorem groupOracleOutput_law (p : PMF α) (hk : 0 < k) :
    (iidStream p).map (groupOracleOutput hk) = (powered p k hk).toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_groupOracleOutput hk) (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact groupOracleOutput_probability p hk a

theorem measurable_groupOracleCalls (hk : 0 < k) :
    Measurable (groupOracleCalls (α := α) hk) :=
  (measurable_stoppedCost (fun b : GroupTrial α k => (b.val.length : ℝ≥0∞))
    (rejectionTime_isStoppingTime groupTrialAccept)).comp (groupTrialDecoder hk).measurable_decode

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem groupTrial_cost_numerator_le (p : PMF α) (hk : 2 ≤ k) :
    2 + ∑ j ∈ Finset.range (k - 2), powerSum p (j + 2) ≤ (k : ℝ≥0∞) := by
  have hs : (∑ j ∈ Finset.range (k - 2), powerSum p (j + 2)) ≤
      ((k - 2 : ℕ) : ℝ≥0∞) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k - 2), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum (fun j _ => powerSum_le_one p (by omega))
      _ = _ := by simp
  calc
    _ ≤ 2 + ((k - 2 : ℕ) : ℝ≥0∞) := add_le_add le_rfl hs
    _ = (k : ℝ≥0∞) := by
      norm_cast
      omega

theorem groupOracleCalls_mean_ne_top (p : PMF α) (hk : 2 ≤ k) :
    (∫⁻ ω, groupOracleCalls (show 0 < k by omega) ω ∂iidStream p) ≠ ⊤ := by
  rw [groupOracleCalls_mean p hk]
  apply ENNReal.div_ne_top
  · exact ne_top_of_le_ne_top (by simp) (groupTrial_cost_numerator_le p hk)
  · exact powerSum_ne_zero p k

theorem groupOracleCalls_real_integrable (p : PMF α) (hk : 2 ≤ k) :
    Integrable (fun ω => (groupOracleCalls (show 0 < k by omega) ω).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top (measurable_groupOracleCalls _).aemeasurable
    (groupOracleCalls_mean_ne_top p hk)

def meanGroupOracleCost (p : PMF α) (k : ℕ) (hk : 0 < k) : ℝ :=
  (∫⁻ ω, groupOracleCalls hk ω ∂iidStream p).toReal

theorem meanGroupOracleCost_eq_integral (p : PMF α) (hk : 2 ≤ k) :
    meanGroupOracleCost p k (by omega) =
      ∫ ω, (groupOracleCalls (show 0 < k by omega) ω).toReal ∂iidStream p := by
  symm
  apply integral_toReal (measurable_groupOracleCalls _).aemeasurable
  exact ae_lt_top (measurable_groupOracleCalls _) (groupOracleCalls_mean_ne_top p hk)

theorem meanGroupOracleCost_formula (p : PMF α) (hk : 2 ≤ k) :
    meanGroupOracleCost p k (by omega) =
      (2 + ∑ j ∈ Finset.range (k - 2), realPowerSum p (j + 2)) / realPowerSum p k := by
  rw [meanGroupOracleCost, groupOracleCalls_mean p hk, ENNReal.toReal_div]
  congr 1
  rw [ENNReal.toReal_add (by norm_num) (by
    exact ENNReal.sum_ne_top.mpr (fun j _ => powerSum_ne_top p (by omega)))]
  rw [ENNReal.toReal_sum (fun j _ => powerSum_ne_top p (by omega))]
  simp only [ENNReal.toReal_ofNat, realPowerSum]

theorem meanGroupOracleCost_square (p : PMF α) :
    meanGroupOracleCost p 2 (by decide) = 2 / realPowerSum p 2 := by
  simp [meanGroupOracleCost_formula p (show 2 ≤ 2 by decide)]

end Probability
end ProbabilityPowering

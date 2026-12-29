import ProbabilityPowering.RejectionTime

set_option autoImplicit false

/-! # Conditional-history marginals and exact pair rejection

Canonical discrete conditioning, full parser pushforward, and an explicit
acceptance coin followed by normalized overlap weights. All failed trials
and both history reads per trial are charged.
-/
noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

variable {H α Ω : Type*}

def historyMarginal (j : PMF (H × α)) : PMF H := j.map Prod.fst
def outcomeMarginal (j : PMF (H × α)) : PMF α := j.map Prod.snd

theorem historyMarginal_apply (j : PMF (H × α)) (h : H) :
    historyMarginal j h = ∑' y, j (h, y) := by
  classical
  rw [historyMarginal, PMF.map_apply, ENNReal.tsum_prod']
  rw [tsum_eq_single h]
  · simp
  · intro h' hh'
    simp [Ne.symm hh']

theorem outcomeMarginal_apply (j : PMF (H × α)) (y : α) :
    outcomeMarginal j y = ∑' h, j (h, y) := by
  classical
  rw [outcomeMarginal, PMF.map_apply, ENNReal.tsum_prod']
  apply tsum_congr
  intro h
  rw [tsum_eq_single y]
  · simp
  · intro y' hy'
    simp [Ne.symm hy']

/-- Exact conditional law at every positive-mass history. The arbitrary
zero-mass branch does not contribute to any expectation. -/
def conditionalLabelLaw (j : PMF (H × α)) (h : H) : PMF α :=
  if hz : historyMarginal j h = 0 then outcomeMarginal j
  else PMF.normalize (fun y => j (h, y))
    (by rw [← historyMarginal_apply]; exact hz)
    (by rw [← historyMarginal_apply]; exact (historyMarginal j).apply_ne_top h)

theorem conditionalLabelLaw_factor (j : PMF (H × α)) (h : H) (y : α) :
    historyMarginal j h * conditionalLabelLaw j h y = j (h, y) := by
  by_cases hz : historyMarginal j h = 0
  · have hj : j (h, y) = 0 := by
      apply le_antisymm _ (zero_le _)
      calc
        j (h, y) ≤ ∑' z, j (h, z) := ENNReal.le_tsum y
        _ = 0 := by rw [← historyMarginal_apply, hz]
    simp [hz, hj]
  · rw [conditionalLabelLaw, dif_neg hz, PMF.normalize_apply, ← historyMarginal_apply]
    rw [← mul_assoc, mul_comm (historyMarginal j h), mul_assoc,
      ENNReal.mul_inv_cancel hz ((historyMarginal j).apply_ne_top h), mul_one]

theorem conditionalLabelLaw_marginal (j : PMF (H × α)) (y : α) :
    (∑' h, historyMarginal j h * conditionalLabelLaw j h y) = outcomeMarginal j y := by
  simp only [conditionalLabelLaw_factor, outcomeMarginal_apply]

theorem conditionalLabelLaw_bind (j : PMF (H × α)) :
    (historyMarginal j).bind (conditionalLabelLaw j) = outcomeMarginal j := by
  ext y
  exact conditionalLabelLaw_marginal j y

/-- A deterministic coarsening and full output parser induce their exact
joint law; all branches retain their natural probabilities. -/
def parsedHistoryJoint (r : PMF Ω) (history : Ω → H) (parse : Ω → α) : PMF (H × α) :=
  r.map (fun ω => (history ω, parse ω))

theorem parsedHistoryJoint_marginals (r : PMF Ω) (history : Ω → H) (parse : Ω → α) :
    historyMarginal (parsedHistoryJoint r history parse) = r.map history ∧
    outcomeMarginal (parsedHistoryJoint r history parse) = r.map parse := by
  constructor <;> simp only [historyMarginal, outcomeMarginal, parsedHistoryJoint,
    PMF.map_comp, Function.comp_def]

theorem parsed_conditionalLaw_marginal (r : PMF Ω) (history : Ω → H) (parse : Ω → α)
    (y : α) :
    (∑' h, (r.map history) h * conditionalLabelLaw (parsedHistoryJoint r history parse) h y) =
      (r.map parse) y := by
  rw [← (parsedHistoryJoint_marginals r history parse).1,
    conditionalLabelLaw_marginal, (parsedHistoryJoint_marginals r history parse).2]

theorem independent_history_overlap_marginal (ν : PMF H) (R : H → PMF α) (y : α) :
    (∑' h₁, ∑' h₂, ν h₁ * ν h₂ * (R h₁ y * R h₂ y)) = (ν.bind R y) ^ 2 := by
  calc
    _ = ∑' h₁, (ν h₁ * R h₁ y) * ∑' h₂, ν h₂ * R h₂ y := by
      apply tsum_congr
      intro h₁
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro h₂
      ring
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.bind_apply, pow_two]

/-- A trial with two known conditional laws. Its Option-valued law gives
Some y exactly the overlap weight r(y)*s(y); None is rejection. -/
def conditionalPairTrial [DecidableEq α] (r s : PMF α) : PMF (Option α) :=
  r.bind (fun x => s.map (fun y => if x = y then some x else none))

theorem conditionalPairTrial_some [DecidableEq α] (r s : PMF α) (a : α) :
    conditionalPairTrial r s (some a) = r a * s a := by
  classical
  have hpoint (x : α) : (s.map (fun y => if x = y then some x else none)) (some a) =
      if x = a then s a else 0 := by
    rw [PMF.map_apply]
    by_cases hx : x = a
    · subst x
      rw [tsum_eq_single a]
      · simp
      · intro y hy
        simp [Ne.symm hy]
    · rw [if_neg hx]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      split_ifs <;> simp_all
  rw [conditionalPairTrial, PMF.bind_apply]
  simp_rw [hpoint]
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx]

def historyPairTrial [DecidableEq α] (ν : PMF H) (R : H → PMF α) : PMF (Option α) :=
  ν.bind (fun h₁ => ν.bind (fun h₂ => conditionalPairTrial (R h₁) (R h₂)))

theorem historyPairTrial_some [DecidableEq α] (ν : PMF H) (R : H → PMF α) (a : α) :
    historyPairTrial ν R (some a) = (ν.bind R a) ^ 2 := by
  simp only [historyPairTrial, PMF.bind_apply, conditionalPairTrial_some]
  change (∑' h₁, ν h₁ * ∑' h₂, ν h₂ * (R h₁ a * R h₂ a)) = (ν.bind R a) ^ 2
  rw [← independent_history_overlap_marginal ν R a]
  apply tsum_congr
  intro h₁
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h₂
  ring

def historyPairAccept : Set (Option α) := Set.range some

def conditionalOverlap (r s : PMF α) : ℝ≥0∞ := ∑' a, r a * s a

theorem conditionalOverlap_le_one (r s : PMF α) : conditionalOverlap r s ≤ 1 := by
  calc
    ∑' a, r a * s a ≤ ∑' a, r a := ENNReal.tsum_le_tsum (fun a => by
      simpa only [mul_one] using mul_le_mul' (le_refl (r a)) (s.coe_le_one a))
    _ = 1 := r.tsum_coe

theorem conditionalOverlap_ne_top (r s : PMF α) : conditionalOverlap r s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (conditionalOverlap_le_one r s)

def overlapAcceptCoin (r s : PMF α) : PMF Bool :=
  PMF.bernoulli (conditionalOverlap r s).toNNReal (by
    simpa only [ENNReal.toNNReal_one] using
      ENNReal.toNNReal_mono ENNReal.one_ne_top (conditionalOverlap_le_one r s))

theorem overlapAcceptCoin_true (r s : PMF α) :
    overlapAcceptCoin r s true = conditionalOverlap r s := by
  rw [overlapAcceptCoin, PMF.bernoulli_apply]
  exact ENNReal.coe_toNNReal (conditionalOverlap_ne_top r s)

theorem overlapAcceptCoin_false (r s : PMF α) :
    overlapAcceptCoin r s false = 1 - conditionalOverlap r s := by
  rw [overlapAcceptCoin, PMF.bernoulli_apply]
  simp only [Bool.cond_false, ENNReal.coe_sub, ENNReal.coe_one,
    ENNReal.coe_toNNReal (conditionalOverlap_ne_top r s)]

def overlapAcceptedLaw (r s : PMF α) (hz : conditionalOverlap r s ≠ 0) : PMF α :=
  PMF.normalize (fun a => r a * s a) hz (conditionalOverlap_ne_top r s)

theorem overlapAcceptedLaw_apply (r s : PMF α) (hz : conditionalOverlap r s ≠ 0) (a : α) :
    overlapAcceptedLaw r s hz a = r a * s a / conditionalOverlap r s := rfl

/-- The paper's two-stage trial: accept with total overlap probability and
then sample a label using normalized overlap weights. Zero overlap rejects. -/
def overlapWeightedTrial (r s : PMF α) : PMF (Option α) :=
  if hz : conditionalOverlap r s = 0 then PMF.pure none
  else (overlapAcceptCoin r s).bind (fun accept =>
    if accept then (overlapAcceptedLaw r s hz).map some else PMF.pure none)

theorem overlapWeightedTrial_some (r s : PMF α) (a : α) :
    overlapWeightedTrial r s (some a) = r a * s a := by
  classical
  by_cases hz : conditionalOverlap r s = 0
  · have ha : r a * s a = 0 := by
      apply le_antisymm _ (zero_le _)
      exact (ENNReal.le_tsum a).trans (le_of_eq hz)
    simp [overlapWeightedTrial, hz, ha, PMF.pure_apply]
  · rw [overlapWeightedTrial, dif_neg hz, PMF.bind_apply, tsum_fintype]
    simp only [Bool.false_eq_true, if_false, PMF.pure_apply, Option.some_ne_none,
      if_true, Fintype.sum_bool, mul_zero, add_zero]
    have hm : ((overlapAcceptedLaw r s hz).map some) (some a) = overlapAcceptedLaw r s hz a := by
      rw [PMF.map_apply]
      simp only [Option.some.injEq]
      rw [tsum_eq_single a]
      · simp
      · intro b hb
        simp [Ne.symm hb]
    rw [hm, overlapAcceptCoin_true, overlapAcceptedLaw_apply, div_eq_mul_inv]
    rw [← mul_assoc, mul_comm (conditionalOverlap r s), mul_assoc,
      ENNReal.mul_inv_cancel hz (conditionalOverlap_ne_top r s), mul_one]

section Rejection

local instance historyPairOptionMeasurable : MeasurableSpace (Option α) := ⊤

variable [DecidableEq α] [Countable α]

omit [DecidableEq α] in
theorem option_some_measure (q : PMF (Option α)) :
    q.toMeasure historyPairAccept = ∑' a, q (some a) := by
  have he : historyPairAccept (α := α) = ⋃ a, ({some a} : Set (Option α)) := by
    ext o
    simp only [historyPairAccept, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    exact exists_congr (fun a => eq_comm)
  have hd : Pairwise (fun a b : α => Disjoint ({some a} : Set (Option α)) {some b}) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro o ha hb
    exact hab (Option.some.inj (ha.symm.trans hb))
  rw [he, measure_iUnion hd (fun a => measurableSet_singleton (some a))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

omit [DecidableEq α] in
theorem option_none_mass (q : PMF (Option α)) :
    q none = 1 - ∑' a, q (some a) := by
  have he : ({none} : Set (Option α)) = historyPairAcceptᶜ := by
    ext o
    cases o <;> simp [historyPairAccept]
  rw [← q.toMeasure_apply_singleton none (measurableSet_singleton none), he,
    prob_compl_eq_one_sub MeasurableSpace.measurableSet_top, option_some_measure]

omit [DecidableEq α] in
theorem pmfOption_eq_of_some (q r : PMF (Option α)) (h : ∀ a, q (some a) = r (some a)) :
    q = r := by
  ext o
  cases o with
  | none => simp only [option_none_mass, h]
  | some a => exact h a

theorem overlapWeightedTrial_eq_conditionalPairTrial (r s : PMF α) :
    overlapWeightedTrial r s = conditionalPairTrial r s := by
  apply pmfOption_eq_of_some
  intro a
  rw [overlapWeightedTrial_some, conditionalPairTrial_some]

omit [DecidableEq α] in
theorem overlapWeightedTrial_acceptance (r s : PMF α) :
    (overlapWeightedTrial r s).toMeasure historyPairAccept = conditionalOverlap r s := by
  simp only [option_some_measure, overlapWeightedTrial_some, conditionalOverlap]

theorem historyPairTrial_eq_weighted (ν : PMF H) (R : H → PMF α) :
    historyPairTrial ν R =
      ν.bind (fun h₁ => ν.bind (fun h₂ => overlapWeightedTrial (R h₁) (R h₂))) := by
  simp only [overlapWeightedTrial_eq_conditionalPairTrial, historyPairTrial]

theorem historyPairTrial_acceptance (ν : PMF H) (R : H → PMF α) :
    (historyPairTrial ν R).toMeasure historyPairAccept = powerSum (ν.bind R) 2 := by
  have he : historyPairAccept (α := α) = ⋃ a, ({some a} : Set (Option α)) := by
    ext o
    simp only [historyPairAccept, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    exact exists_congr (fun a => eq_comm)
  have hd : Pairwise (fun a b : α => Disjoint ({some a} : Set (Option α)) {some b}) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro o ha hb
    exact hab (Option.some.inj (ha.symm.trans hb))
  rw [he, measure_iUnion hd (fun a => measurableSet_singleton (some a))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    historyPairTrial_some, powerSum]

theorem historyPair_ae_finite (ν : PMF H) (R : H → PMF α) :
    ∀ᵐ σ ∂iidStream (historyPairTrial ν R), rejectionTime historyPairAccept σ ≠ ⊤ := by
  apply iidStream_ae_rejection_finite
  rw [historyPairTrial_acceptance]
  exact powerSum_ne_zero (ν.bind R) 2

theorem historyPair_selected_probability (ν : PMF H) (R : H → PMF α) (a : α) :
    iidStream (historyPairTrial ν R) {σ | rejectionSelected historyPairAccept σ = some a} =
      powered (ν.bind R) 2 (by decide) a := by
  have hp : (historyPairTrial ν R).toMeasure historyPairAccept ≠ 0 := by
    rw [historyPairTrial_acceptance]
    exact powerSum_ne_zero (ν.bind R) 2
  change iidStream (historyPairTrial ν R)
    {σ | rejectionSelected historyPairAccept σ ∈ ({some a} : Set (Option α))} = _
  rw [iidStream_rejectionSelected_probability _ _ _ hp,
    Set.inter_singleton_of_mem (show some a ∈ historyPairAccept from ⟨a, rfl⟩),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    historyPairTrial_some, historyPairTrial_acceptance, powered_apply]

/-- Total-function default only on the null nontermination event. -/
def historyPairOutput (default : α) (σ : ℕ → Option α) : α :=
  (rejectionSelected historyPairAccept σ).getD default

theorem historyPair_ae_selected_some (ν : PMF H) (R : H → PMF α) :
    ∀ᵐ σ ∂iidStream (historyPairTrial ν R),
      ∃ a, rejectionSelected historyPairAccept σ = some a := by
  filter_upwards [historyPair_ae_finite ν R] with σ hσ
  have hex := (rejectionTime_ne_top_iff historyPairAccept σ).mp hσ
  rw [rejectionSelected, dif_pos hex]
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  exact ⟨a, ha.symm⟩

theorem historyPairOutput_probability (ν : PMF H) (R : H → PMF α) (default a : α) :
    iidStream (historyPairTrial ν R) {σ | historyPairOutput default σ = a} =
      powered (ν.bind R) 2 (by decide) a := by
  rw [← historyPair_selected_probability ν R a]
  apply measure_congr
  filter_upwards [historyPair_ae_selected_some ν R] with σ hσ
  obtain ⟨b, hb⟩ := hσ
  change (historyPairOutput default σ = a) = (rejectionSelected historyPairAccept σ = some a)
  simp [historyPairOutput, hb]

omit [DecidableEq α] in
theorem measurable_historyPairOutput [MeasurableSpace α] (default : α) :
    Measurable (historyPairOutput default) :=
  (measurable_of_countable (fun o : Option α => o.getD default)).comp
    (measurable_rejectionSelected historyPairAccept)

theorem historyPairOutput_law [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : PMF H) (R : H → PMF α) (default : α) :
    (iidStream (historyPairTrial ν R)).map (historyPairOutput default) =
      (powered (ν.bind R) 2 (by decide)).toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (measurable_historyPairOutput default) (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  exact historyPairOutput_probability ν R default a

/-- Every trial reads two histories; rejected trials are included. -/
def historyPairCalls (σ : ℕ → Option α) : ℝ≥0∞ :=
  stoppedCost (fun _ => 2) (rejectionTime historyPairAccept) σ

omit [DecidableEq α] [Countable α] in
theorem historyPairCalls_eq (σ : ℕ → Option α) :
    historyPairCalls σ = 2 * ENat.toENNReal (rejectionTime historyPairAccept σ) := by
  rw [historyPairCalls, stoppedCost, ENNReal.tsum_mul_left, tsum_requestIndicator]

theorem historyPairCalls_mean (ν : PMF H) (R : H → PMF α) :
    (∫⁻ σ, historyPairCalls σ ∂iidStream (historyPairTrial ν R)) =
      2 / powerSum (ν.bind R) 2 := by
  change (∫⁻ σ, stoppedCost (fun _ : Option α => 2) (rejectionTime historyPairAccept) σ
    ∂iidStream (historyPairTrial ν R)) = _
  rw [iidStream_rejection_totalCost, historyPairTrial_acceptance]
  simp

theorem historyPairCalls_mean_ne_top (ν : PMF H) (R : H → PMF α) :
    (∫⁻ σ, historyPairCalls σ ∂iidStream (historyPairTrial ν R)) ≠ ⊤ := by
  rw [historyPairCalls_mean, div_eq_mul_inv]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr (powerSum_ne_zero _ _))

omit [DecidableEq α] in
theorem measurable_historyPairCalls : Measurable (historyPairCalls (α := α)) :=
  measurable_stoppedCost _ (rejectionTime_isStoppingTime historyPairAccept)

theorem historyPairCalls_integrable (ν : PMF H) (R : H → PMF α) :
    Integrable (fun σ => (historyPairCalls σ).toReal) (iidStream (historyPairTrial ν R)) :=
  integrable_toReal_of_lintegral_ne_top measurable_historyPairCalls.aemeasurable
    (historyPairCalls_mean_ne_top ν R)

theorem historyPairCalls_real_mean (ν : PMF H) (R : H → PMF α) :
    (∫ σ, (historyPairCalls σ).toReal ∂iidStream (historyPairTrial ν R)) =
      2 / realPowerSum (ν.bind R) 2 := by
  rw [integral_toReal measurable_historyPairCalls.aemeasurable
    (ae_lt_top measurable_historyPairCalls (historyPairCalls_mean_ne_top ν R)), historyPairCalls_mean]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, realPowerSum]

end Rejection
end ProbabilityPowering

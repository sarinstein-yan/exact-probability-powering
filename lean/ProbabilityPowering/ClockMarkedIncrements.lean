import ProbabilityPowering.ClockWordIncrements
import ProbabilityPowering.PoissonMarking

set_option autoImplicit false

/-! # Original label-count increments, jointly over labels and time intervals -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

def clockGridLabelIncrement (t : ℕ → ℝ≥0) (n : ℕ) (z : (ℕ → α) × (ℕ → ℝ)) : α → ℕ :=
  fun a => clockLabelCounts (t (n + 1)) z a - clockLabelCounts (t n) z a

omit [DecidableEq α] in
theorem clockWord_append_gridWord (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ)
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) :
    clockWord (t (n + 1)) z = clockWord (t n) z ++ clockGridWord t n z := by
  have hm : arrivalNumber (t n) z.2 ≤ arrivalNumber (t (n + 1)) z.2 :=
    arrivalNumber_monotone hξ (ht (Nat.le_succ n))
  change samples z.1 (arrivalNumber (t (n + 1)) z.2) =
    samples z.1 (arrivalNumber (t n) z.2) ++
      samples (shiftStream z.1 (arrivalNumber (t n) z.2))
        (arrivalNumber (t (n + 1)) z.2 - arrivalNumber (t n) z.2)
  simpa only [Nat.add_sub_of_le hm] using samples_add z.1
    (arrivalNumber (t n) z.2) (arrivalNumber (t (n + 1)) z.2 - arrivalNumber (t n) z.2)

theorem clockGridLabelIncrement_eq_wordCounts (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ)
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) :
    clockGridLabelIncrement t n z = wordCounts (clockGridWord t n z) := by
  funext a
  simp only [clockGridLabelIncrement, clockLabelCounts, wordCounts,
    clockWord_append_gridWord t ht n hξ, List.count_append, Nat.add_sub_cancel_left]

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance clockMarkedIncrementsListMeasurable : MeasurableSpace (List α) := ⊤

theorem measurable_clockGridLabelIncrement (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (clockGridLabelIncrement (α := α) t n) := by
  apply measurable_pi_lambda
  intro a
  exact ((measurable_pi_apply a).comp (measurable_clockLabelCounts (t (n + 1)))).sub
    ((measurable_pi_apply a).comp (measurable_clockLabelCounts (t n)))

theorem measurable_clockGridLabel_coordinate (t : ℕ → ℝ≥0) (n : ℕ) (a : α) :
    Measurable (fun z => clockGridLabelIncrement t n z a) :=
  (measurable_pi_apply a).comp (measurable_clockGridLabelIncrement t n)

omit [Countable α] [MeasurableSingletonClass α] in
theorem clockedOracle_ae_gridLabelIncrement_wordCounts (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) :
    ∀ᵐ z ∂clockedOracleLaw p, ∀ n,
      clockGridLabelIncrement t n z = wordCounts (clockGridWord t n z) := by
  have hξ : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  filter_upwards [hξ] with z hz
  exact fun n => clockGridLabelIncrement_eq_wordCounts t ht n hz

theorem clockedOracle_gridLabelIncrement_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) :
    (clockedOracleLaw p).map (clockGridLabelIncrement t n) =
      poissonCountsLaw (sourceRates p) (t (n + 1) - t n) := by
  have he : clockGridLabelIncrement t n =ᵐ[clockedOracleLaw p] wordCounts ∘ clockGridWord t n := by
    filter_upwards [clockedOracle_ae_gridLabelIncrement_wordCounts p t ht] with z hz
    exact hz n
  rw [Measure.map_congr he, ← Measure.map_map (measurable_of_countable wordCounts)
    (measurable_clockGridWord t n), clockedOracle_gridWord_law p t ht ht0 n,
    PMF.toMeasure_map wordCounts _ (measurable_of_countable wordCounts)]
  exact markedCountLaw_eq_poissonCounts p (t (n + 1) - t n)

theorem clockGridLabelVectors_independent (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    iIndepFun (clockGridLabelIncrement t) (clockedOracleLaw p) := by
  have h := (clockGridWords_independent p t ht ht0).comp
    (fun _ => wordCounts) (fun _ => measurable_of_countable wordCounts)
  apply (iIndepFun_congr (f := fun n => wordCounts ∘ clockGridWord t n)
    (g := clockGridLabelIncrement t) ?_).mp h
  intro n
  filter_upwards [clockedOracle_ae_gridLabelIncrement_wordCounts p t ht] with z hz
  exact (hz n).symm

theorem clockedOracle_gridLabel_coordinate_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) (a : α) :
    (clockedOracleLaw p).map (fun z => clockGridLabelIncrement t n z a) =
      poissonMeasure (sourceRates p a * (t (n + 1) - t n)) := by
  have h := congrArg (fun μ : Measure (α → ℕ) => μ.map (fun c => c a))
    (clockedOracle_gridLabelIncrement_law p t ht ht0 n)
  dsimp only at h
  rw [Measure.map_map (measurable_pi_apply a) (measurable_clockGridLabelIncrement t n),
    poissonCountsLaw, Measure.infinitePi_map_eval] at h
  exact h

theorem clockGridLabelWithinInterval_independent (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) :
    iIndepFun (fun a z => clockGridLabelIncrement t n z a) (clockedOracleLaw p) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun a =>
    measurable_clockGridLabel_coordinate t n a)).mpr
  simp only [clockedOracle_gridLabel_coordinate_law p t ht ht0]
  exact clockedOracle_gridLabelIncrement_law p t ht ht0 n

theorem clockGridLabelIncrements_independent (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    iIndepFun (fun v : α × ℕ => fun z => clockGridLabelIncrement t v.2 z v.1)
      (clockedOracleLaw p) := by
  have h := iIndepFun_uncurry' (X := fun n a z => clockGridLabelIncrement t n z a)
    (fun n a => measurable_clockGridLabel_coordinate t n a)
    (clockGridLabelVectors_independent p t ht ht0)
    (clockGridLabelWithinInterval_independent p t ht ht0)
  exact h.precomp (Equiv.prodComm α ℕ).injective

theorem clockedOracle_gridLabelIncrements_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    (clockedOracleLaw p).map (fun z => fun v : α × ℕ => clockGridLabelIncrement t v.2 z v.1) =
      Measure.infinitePi (fun v : α × ℕ =>
        poissonMeasure (sourceRates p v.1 * (t (v.2 + 1) - t v.2))) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun v : α × ℕ =>
    measurable_clockGridLabel_coordinate t v.2 v.1)).mp
      (clockGridLabelIncrements_independent p t ht ht0)]
  simp only [clockedOracle_gridLabel_coordinate_law p t ht ht0]

theorem clockedOracle_labelGridIncrements_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    (clockedOracleLaw p).map (fun z a n => clockGridLabelIncrement t n z a) =
      Measure.infinitePi (fun a => Measure.infinitePi (fun n =>
        poissonMeasure (sourceRates p a * (t (n + 1) - t n)))) := by
  have h := congrArg (fun μ : Measure (α × ℕ → ℕ) =>
    μ.map (MeasurableEquiv.curry α ℕ ℕ)) (clockedOracle_gridLabelIncrements_law p t ht ht0)
  dsimp only at h
  rw [Measure.map_map (MeasurableEquiv.curry α ℕ ℕ).measurable
    (measurable_pi_lambda _ (fun v : α × ℕ =>
      measurable_clockGridLabel_coordinate t v.2 v.1)),
    Measure.infinitePi_map_curry (fun a n =>
      poissonMeasure (sourceRates p a * (t (n + 1) - t n)))] at h
  exact h

end ProbabilityPowering

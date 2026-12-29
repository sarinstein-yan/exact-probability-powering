import ProbabilityPowering.ClockMarkedIncrements

set_option autoImplicit false

/-! # Independent complete label-count paths on each time grid -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

def natPrefixCounts (v : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, v i

theorem measurable_natPrefixCounts : Measurable natPrefixCounts :=
  measurable_pi_lambda _ (fun n =>
    Finset.measurable_sum (Finset.range n) (fun i _ => measurable_pi_apply i))

def poissonGridCountLaw (r : ℝ≥0) (t : ℕ → ℝ≥0) : Measure (ℕ → ℕ) :=
  (Measure.infinitePi (fun n => poissonMeasure (r * (t (n + 1) - t n)))).map natPrefixCounts

instance poissonGridCountLaw_isProbability (r : ℝ≥0) (t : ℕ → ℝ≥0) :
    IsProbabilityMeasure (poissonGridCountLaw r t) :=
  Measure.isProbabilityMeasure_map measurable_natPrefixCounts.aemeasurable

variable {α : Type*} [DecidableEq α]

theorem clockLabelCounts_grid_sum (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) (a : α) (n : ℕ) :
    clockLabelCounts (t n) z a = natPrefixCounts (fun i => clockGridLabelIncrement t i z a) n := by
  induction n with
  | zero =>
    rw [ht0]
    change (samples z.1 (arrivalNumber 0 z.2)).count a = 0
    rw [arrivalNumber_zero hξ]
    rfl
  | succ n ih =>
    dsimp only [natPrefixCounts] at ih
    change clockLabelCounts (t (n + 1)) z a =
      ∑ i ∈ Finset.range (n + 1), clockGridLabelIncrement t i z a
    rw [Finset.sum_range_succ, ← ih, clockGridLabelIncrement_eq_wordCounts t ht n hξ]
    change (clockWord (t (n + 1)) z).count a =
      (clockWord (t n) z).count a + (clockGridWord t n z).count a
    rw [clockWord_append_gridWord t ht n hξ, List.count_append]

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurable_labelGridCounts (t : ℕ → ℝ≥0) (a : α) :
    Measurable (fun z n => clockLabelCounts (t n) z a) :=
  measurable_pi_lambda _ (fun n => (measurable_pi_apply a).comp (measurable_clockLabelCounts (t n)))

theorem clockedOracle_labelGridCounts_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    (clockedOracleLaw p).map (fun z a n => clockLabelCounts (t n) z a) =
      Measure.infinitePi (fun a => poissonGridCountLaw (sourceRates p a) t) := by
  have hξ : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  have he : (fun z a n => clockLabelCounts (t n) z a) =ᵐ[clockedOracleLaw p]
      (fun v : α → ℕ → ℕ => fun a => natPrefixCounts (v a)) ∘
        (fun z a n => clockGridLabelIncrement t n z a) := by
    filter_upwards [hξ] with z hz
    funext a n
    exact clockLabelCounts_grid_sum t ht ht0 hz a n
  have hm : Measurable (fun v : α → ℕ → ℕ => fun a => natPrefixCounts (v a)) :=
    measurable_pi_lambda _ (fun a => measurable_natPrefixCounts.comp (measurable_pi_apply a))
  have hg : Measurable (fun z (a : α) n => clockGridLabelIncrement t n z a) :=
    measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun n =>
      measurable_clockGridLabel_coordinate t n a))
  rw [Measure.map_congr he, ← Measure.map_map hm hg,
    clockedOracle_labelGridIncrements_law p t ht ht0,
    Measure.infinitePi_map_pi _ (fun _ => measurable_natPrefixCounts)]
  rfl

theorem clockedOracle_oneLabelGrid_law (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) (a : α) :
    (clockedOracleLaw p).map (fun z n => clockLabelCounts (t n) z a) =
      poissonGridCountLaw (sourceRates p a) t := by
  have h := congrArg (fun μ : Measure (α → ℕ → ℕ) => μ.map (fun c => c a))
    (clockedOracle_labelGridCounts_law p t ht ht0)
  dsimp only at h
  rw [Measure.map_map (measurable_pi_apply a)
    (measurable_pi_lambda _ (fun a => measurable_labelGridCounts t a)),
    Measure.infinitePi_map_eval] at h
  exact h

theorem clockLabelGridProcesses_independent (p : PMF α) (t : ℕ → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    iIndepFun (fun a z n => clockLabelCounts (t n) z a) (clockedOracleLaw p) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun a => measurable_labelGridCounts t a)).mpr
  simp only [clockedOracle_oneLabelGrid_law p t ht ht0]
  exact clockedOracle_labelGridCounts_law p t ht ht0

end ProbabilityPowering

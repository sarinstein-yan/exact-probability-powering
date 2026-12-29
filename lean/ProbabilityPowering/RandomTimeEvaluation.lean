import ProbabilityPowering.ClockPathRegularity
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false

/-! # Measurable evaluation of locally constant count paths at a random time -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical Topology

/-- A countable grid of strictly positive rational times. -/
def rationalGridTime (n m : ℕ) : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)

/-- Round a nonnegative time strictly upwards on the mesh of width 1/(n+1). -/
def upperTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  rationalGridTime n ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊

theorem lt_upperTime (n : ℕ) (t : ℝ≥0) : t < upperTime n t := by
  change (t : ℝ) < (((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) /
    ((n + 1 : ℕ) : ℝ))
  simp only [Nat.cast_add, Nat.cast_one]
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  simpa only [mul_comm] using Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))

theorem upperTime_le (n : ℕ) (t : ℝ≥0) :
    (upperTime n t : ℝ) ≤ t + 1 / ((n : ℝ) + 1) := by
  change (((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) /
    ((n + 1 : ℕ) : ℝ)) ≤ _
  simp only [Nat.cast_add, Nat.cast_one]
  have hn : (0 : ℝ) < n + 1 := by positivity
  apply (div_le_iff₀ hn).mpr
  have hf := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ))
  rw [add_mul (t : ℝ), div_mul_cancel₀ _ (ne_of_gt hn)]
  nlinarith

theorem upperTime_eventually_right (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (t : ℝ) ≤ upperTime n t ∧ (upperTime n t : ℝ) < t + δ := by
  have hh : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [hh] with n hn
  exact ⟨(lt_upperTime n t).le, (upperTime_le n t).trans_lt (by linarith)⟩

theorem measurable_upperTimeIndex (n : ℕ) :
    Measurable (fun t : ℝ≥0 => ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_subtype_coe)

theorem measurable_upperTime_eval (n : ℕ) :
    Measurable (fun z : (ℝ≥0 → ℕ) × ℝ≥0 => z.1 (upperTime n z.2)) := by
  have he : Measurable (fun z : (ℝ≥0 → ℕ) × ℕ => z.1 (rationalGridTime n z.2)) :=
    measurable_from_prod_countable_left (fun m => measurable_pi_apply (rationalGridTime n m))
  exact he.comp (measurable_fst.prodMk ((measurable_upperTimeIndex n).comp measurable_snd))

/-- An event defined on the full product path space using only countably many
measurable approximations. On a path constant just to the right of t it is
equivalent to the count at t being c. -/
def rightSampleEvent (c : ℕ) : Set ((ℝ≥0 → ℕ) × ℝ≥0) :=
  {z | ∀ᶠ n : ℕ in atTop, z.1 (upperTime n z.2) = c}

theorem measurableSet_rightSampleEvent (c : ℕ) : MeasurableSet (rightSampleEvent c) := by
  have he : rightSampleEvent c =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {z | z.1 (upperTime n z.2) = c} := by
    ext z
    simp only [rightSampleEvent, mem_setOf_eq, mem_iUnion, mem_iInter, eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion (fun N => MeasurableSet.iInter (fun n =>
    MeasurableSet.iInter (fun _ => measurableSet_eq_fun (measurable_upperTime_eval n)
      measurable_const)))

theorem mem_rightSampleEvent_iff {X : ℝ≥0 → ℕ} {t : ℝ≥0} (c : ℕ)
    (hX : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < t + δ → X s = X t) :
    (X, t) ∈ rightSampleEvent c ↔ X t = c := by
  obtain ⟨δ, hδ, hX⟩ := hX
  have he : ∀ᶠ n : ℕ in atTop, X (upperTime n t) = X t := by
    filter_upwards [upperTime_eventually_right t hδ] with n hn
    exact hX _ hn.1 hn.2
  constructor
  · intro hc
    obtain ⟨n, hn, hnc⟩ := (he.and hc).exists
    exact hn.symm.trans hnc
  · intro hc
    exact he.mono (fun _ hn => hn.trans hc)

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem clockLabelProcess_mem_rightSampleEvent_iff
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) (a : α) (t : ℝ≥0) (c : ℕ) :
    (clockLabelProcess a z, t) ∈ rightSampleEvent c ↔ clockLabelProcess a z t = c := by
  apply mem_rightSampleEvent_iff
  obtain ⟨δ, hδ, h⟩ := clockLabelCounts_right_stable (z := z) hξ t.coe_nonneg
  refine ⟨δ, hδ, fun s hst hs => ?_⟩
  exact congrFun (h s hst hs) a

omit [Countable α] [MeasurableSingletonClass α] in
theorem clockedOracle_ae_rightSampleEvent (p : PMF α) (a : α)
    (T : ((ℕ → α) × (ℕ → ℝ)) → ℝ≥0) (c : ℕ) :
    ∀ᵐ z ∂clockedOracleLaw p,
      (clockLabelProcess a z, T z) ∈ rightSampleEvent c ↔ clockLabelProcess a z (T z) = c := by
  have hc : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  filter_upwards [hc] with z hz
  exact clockLabelProcess_mem_rightSampleEvent_iff hz a (T z) c

end ProbabilityPowering

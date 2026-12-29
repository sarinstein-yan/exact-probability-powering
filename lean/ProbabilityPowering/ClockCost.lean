import ProbabilityPowering.ExponentialClocks
import ProbabilityPowering.PredictableCost

set_option autoImplicit false

/-!
# Clock time attached independently to a stopped oracle stream

The label-dependent stopping index and independent exponential intervals live
on a product space. Nonnegative Tonelli proves equality of expected elapsed
time and expected calls before any finiteness of either expectation is known.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter
open scoped ENNReal Classical

variable {α : Type*}

def clockedTime (τ : (ℕ → α) → WithTop ℕ) (z : (ℕ → α) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∑' r, requestIndicator τ r z.1 * ENNReal.ofReal (z.2 r)

theorem clockedTime_of_eq (τ : (ℕ → α) → WithTop ℕ) (z : (ℕ → α) × (ℕ → ℝ))
    (n : ℕ) (ht : τ z.1 = n) :
    clockedTime τ z = ∑ r ∈ Finset.range n, ENNReal.ofReal (z.2 r) := by
  unfold clockedTime
  rw [tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    simp [requestIndicator, ht, hrn]
  · intro r hr
    have hnr : n ≤ r := by simpa using hr
    simp [requestIndicator, ht, not_lt.mpr hnr]

theorem clockedTime_of_eq_prefix (τ : (ℕ → α) → WithTop ℕ) (z : (ℕ → α) × (ℕ → ℝ))
    (n : ℕ) (ht : τ z.1 = n) (hξ : ∀ r, 0 ≤ z.2 r) :
    clockedTime τ z = ENNReal.ofReal (clockPrefix z.2 n) := by
  rw [clockedTime_of_eq τ z n ht, clockPrefix,
    ENNReal.ofReal_sum_of_nonneg (fun r _ => hξ r)]

theorem clockedTime_ne_top_of_eq (τ : (ℕ → α) → WithTop ℕ) (z : (ℕ → α) × (ℕ → ℝ))
    (n : ℕ) (ht : τ z.1 = n) : clockedTime τ z ≠ ⊤ := by
  rw [clockedTime_of_eq τ z n ht]
  exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

def clockedOracleLaw (p : PMF α) : Measure ((ℕ → α) × (ℕ → ℝ)) :=
  (iidStream p).prod exponentialClocks

instance (p : PMF α) : IsProbabilityMeasure (clockedOracleLaw p) :=
  inferInstanceAs (IsProbabilityMeasure ((iidStream p).prod exponentialClocks))

omit [Countable α] [MeasurableSingletonClass α] in
theorem clockedOracle_label_law (p : PMF α) :
    (clockedOracleLaw p).map Prod.fst = iidStream p :=
  measurePreserving_fst.map_eq

omit [Countable α] [MeasurableSingletonClass α] in
theorem clockedOracle_clock_law (p : PMF α) :
    (clockedOracleLaw p).map Prod.snd = exponentialClocks :=
  measurePreserving_snd.map_eq

theorem measurable_clockedTime {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (sampleFiltration (α := α)) τ) : Measurable (clockedTime τ) := by
  apply Measurable.ennreal_tsum
  intro r
  have hξ : Measurable (fun ξ : ℕ → ℝ => ENNReal.ofReal (ξ r)) := by fun_prop
  exact ((measurable_requestIndicator hτ r).comp measurable_fst).mul
    (hξ.comp measurable_snd)

theorem clockedTime_mean (p : PMF α) {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (sampleFiltration (α := α)) τ) :
    (∫⁻ z, clockedTime τ z ∂clockedOracleLaw p) =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidStream p := by
  have hm (r : ℕ) : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) =>
      requestIndicator τ r z.1 * ENNReal.ofReal (z.2 r)) := by
    have hξ : Measurable (fun ξ : ℕ → ℝ => ENNReal.ofReal (ξ r)) := by fun_prop
    exact ((measurable_requestIndicator hτ r).comp measurable_fst).mul
      (hξ.comp measurable_snd)
  calc
    (∫⁻ z, clockedTime τ z ∂clockedOracleLaw p) =
        ∑' r, ∫⁻ z, requestIndicator τ r z.1 * ENNReal.ofReal (z.2 r) ∂clockedOracleLaw p :=
      lintegral_tsum (fun r => (hm r).aemeasurable)
    _ = ∑' r, ∫⁻ ω, requestIndicator τ r ω ∂iidStream p := by
      apply tsum_congr
      intro r
      have hξ : Measurable (fun ξ : ℕ → ℝ => ENNReal.ofReal (ξ r)) := by fun_prop
      change (∫⁻ z, requestIndicator τ r z.1 * ENNReal.ofReal (z.2 r)
        ∂(iidStream p).prod exponentialClocks) = _
      rw [lintegral_prod_mul (measurable_requestIndicator hτ r).aemeasurable
        hξ.aemeasurable,
        exponentialClocks_lintegral_coordinate, mul_one]
    _ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidStream p := by
      rw [← lintegral_tsum (fun r => (measurable_requestIndicator hτ r).aemeasurable)]
      simp only [tsum_requestIndicator]

variable [DecidableEq α]

def clockedCollisionTime (k : ℕ) : ((ℕ → α) × (ℕ → ℝ)) → ℝ≥0∞ :=
  clockedTime (collisionTime k)

theorem measurable_clockedCollisionTime (k : ℕ) :
    Measurable (clockedCollisionTime (α := α) k) :=
  measurable_clockedTime (collisionTime_isStoppingTime k)

theorem clockedCollisionTime_mean (p : PMF α) (k : ℕ) :
    (∫⁻ z, clockedCollisionTime k z ∂clockedOracleLaw p) =
      ∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p :=
  clockedTime_mean p (collisionTime_isStoppingTime k)

omit [Countable α] in
theorem clockedCollisionTime_ae_prefix (p : PMF α) (k : ℕ) :
    ∀ᵐ z ∂clockedOracleLaw p, ∃ n : ℕ, collisionTime k z.1 = n ∧
      clockedCollisionTime k z = ENNReal.ofReal (clockPrefix z.2 n) ∧
      StrictMono (clockPrefix z.2) := by
  have hlabel : ∀ᵐ z ∂clockedOracleLaw p, collisionTime k z.1 ≠ ⊤ := by
    exact (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      (iidStream_ae_collisionTime_finite p k)
  have hclock : ∀ᵐ z ∂clockedOracleLaw p, ∀ r, 0 < z.2 r := by
    exact (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_pos
  filter_upwards [hlabel, hclock] with z hz hξ
  cases ht : collisionTime k z.1 with
  | top => exact False.elim (hz ht)
  | coe n =>
    exact ⟨n, rfl, clockedTime_of_eq_prefix _ z n ht (fun r => (hξ r).le),
      clockPrefix_strictMono hξ⟩

omit [Countable α] in
theorem clockedCollisionTime_ae_finite (p : PMF α) (k : ℕ) :
    ∀ᵐ z ∂clockedOracleLaw p, clockedCollisionTime k z ≠ ⊤ := by
  filter_upwards [clockedCollisionTime_ae_prefix p k] with z hz
  obtain ⟨n, _, ht, _⟩ := hz
  rw [ht]
  exact ENNReal.ofReal_ne_top

end Probability
end ProbabilityPowering

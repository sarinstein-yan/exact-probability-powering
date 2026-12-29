import ProbabilityPowering.StreamLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Real.ENatENNReal

set_option autoImplicit false

/-!
# Nonnegative cost at an IID stopping time

The next observation is independent of the decision to request it. Tonelli
therefore gives Wald's first identity for nonnegative costs, allowing infinite
expectations. No independence between different features of one observation
is assumed.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

variable {α : Type*}

def requestIndicator (τ : (ℕ → α) → WithTop ℕ) (n : ℕ) (ω : ℕ → α) : ℝ≥0∞ :=
  if (n : WithTop ℕ) < τ ω then 1 else 0

def stoppedCost (g : α → ℝ≥0∞) (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) : ℝ≥0∞ :=
  ∑' n, g (ω n) * requestIndicator τ n ω

theorem tsum_requestIndicator (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) :
    (∑' n, requestIndicator τ n ω) = ENat.toENNReal (τ ω) := by
  unfold requestIndicator
  generalize τ ω = t
  cases t with
  | top =>
    change (∑' n : ℕ, if (n : WithTop ℕ) < ⊤ then (1 : ℝ≥0∞) else 0) = ⊤
    simp [ENNReal.tsum_const_eq_top_of_ne_zero (by simp : (1 : ℝ≥0∞) ≠ 0)]
  | coe m =>
    change (∑' n : ℕ, if (n : WithTop ℕ) < (m : WithTop ℕ) then (1 : ℝ≥0∞) else 0) = m
    rw [tsum_eq_sum (s := Finset.range m)]
    · simp +contextual [Finset.filter_true_of_mem]
    · intro n hn
      have hmn : m ≤ n := by simpa using hn
      simp [not_lt.mpr hmn]

theorem stoppedCost_of_eq (g : α → ℝ≥0∞) (τ : (ℕ → α) → WithTop ℕ)
    (ω : ℕ → α) (m : ℕ) (hτ : τ ω = m) :
    stoppedCost g τ ω = ∑ n ∈ Finset.range m, g (ω n) := by
  unfold stoppedCost
  rw [tsum_eq_sum (s := Finset.range m)]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnm : n < m := Finset.mem_range.mp hn
    simp [requestIndicator, hτ, hnm]
  · intro n hn
    have hmn : m ≤ n := by simpa using hn
    simp [requestIndicator, hτ, not_lt.mpr hmn]

section Probability

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance : MeasurableSpace (List α) := ⊤

theorem iidStream_coordinate_indep_samples (p : PMF α) (n : ℕ) :
    IndepFun (fun ω : ℕ → α => ω n) (fun ω => samples ω n) (iidStream p) := by
  have hd : Disjoint ({n} : Finset ℕ) (Finset.range n) := by simp
  have hi := (iidStream_independent p).indepFun_finset {n} (Finset.range n) hd
    (fun i => measurable_pi_apply i)
  let left : (({n} : Finset ℕ) → α) → α := fun u => u ⟨n, by simp⟩
  let right : ((Finset.range n) → α) → List α := fun u =>
    List.ofFn (fun i : Fin n => u ⟨i, by simp⟩)
  have h := hi.comp (measurable_of_countable left) (measurable_of_countable right)
  exact h

theorem measurable_requestIndicator {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (sampleFiltration (α := α)) τ) (n : ℕ) :
    Measurable (requestIndicator τ n) := by
  have hm : MeasurableSet {ω : ℕ → α | (n : WithTop ℕ) < τ ω} := by
    simpa only [Set.compl_setOf, not_le] using
      (measurableSet_of_filtration (hτ n)).compl
  exact Measurable.ite hm measurable_const measurable_const

theorem iidStream_cost_indep_request (p : PMF α) (g : α → ℝ≥0∞)
    {τ : (ℕ → α) → WithTop ℕ} (hτ : IsStoppingTime (sampleFiltration (α := α)) τ)
    (n : ℕ) : IndepFun (fun ω => g (ω n)) (requestIndicator τ n) (iidStream p) := by
  have hm : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → α => samples ω n) ⊤]
      {ω | τ ω ≤ n} := hτ n
  obtain ⟨A, _, hA⟩ := hm
  let ψ : List α → ℝ≥0∞ := fun xs => if xs ∈ A then 0 else 1
  have hψ : ∀ ω : ℕ → α, ψ (samples ω n) = requestIndicator τ n ω := by
    intro ω
    have hm : samples ω n ∈ A ↔ τ ω ≤ n := Set.ext_iff.mp hA ω
    by_cases hs : samples ω n ∈ A
    · have hle := hm.mp hs
      simp [ψ, requestIndicator, hs, not_lt.mpr hle]
    · have hlt : (n : WithTop ℕ) < τ ω := lt_of_not_ge (fun h => hs (hm.mpr h))
      simp [ψ, requestIndicator, hs, hlt]
  have hi := (iidStream_coordinate_indep_samples p n).comp
    (measurable_of_countable g) (measurable_of_countable ψ)
  change IndepFun (fun ω => g (ω n)) (fun ω => ψ (samples ω n)) (iidStream p) at hi
  simpa only [hψ] using hi

theorem iidStream_lintegral_coordinate (p : PMF α) (g : α → ℝ≥0∞) (n : ℕ) :
    (∫⁻ ω, g (ω n) ∂iidStream p) = ∫⁻ a, g a ∂p.toMeasure := by
  rw [← lintegral_map (measurable_of_countable g) (measurable_pi_apply n),
    iidStream, Measure.infinitePi_map_eval]

theorem measurable_stoppedCost (g : α → ℝ≥0∞) {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (sampleFiltration (α := α)) τ) : Measurable (stoppedCost g τ) := by
  exact Measurable.ennreal_tsum (fun n =>
    ((measurable_of_countable g).comp (measurable_pi_apply n)).mul
      (measurable_requestIndicator hτ n))

theorem measurable_stoppingTimeENNReal {τ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (sampleFiltration (α := α)) τ) :
    Measurable (fun ω => ENat.toENNReal (τ ω)) := by
  have hm := Measurable.ennreal_tsum (fun n => measurable_requestIndicator hτ n)
  simpa only [tsum_requestIndicator] using hm

theorem iidStream_lintegral_stoppedCost (p : PMF α) (g : α → ℝ≥0∞)
    {τ : (ℕ → α) → WithTop ℕ} (hτ : IsStoppingTime (sampleFiltration (α := α)) τ) :
    (∫⁻ ω, stoppedCost g τ ω ∂iidStream p) =
      (∫⁻ a, g a ∂p.toMeasure) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidStream p := by
  let M := ∫⁻ a, g a ∂p.toMeasure
  have hm (n : ℕ) : Measurable (fun ω : ℕ → α => g (ω n)) :=
    (measurable_of_countable g).comp (measurable_pi_apply n)
  calc
    (∫⁻ ω, stoppedCost g τ ω ∂iidStream p) =
        ∑' n, ∫⁻ ω, g (ω n) * requestIndicator τ n ω ∂iidStream p :=
      lintegral_tsum (fun n => ((hm n).mul (measurable_requestIndicator hτ n)).aemeasurable)
    _ = ∑' n, M * ∫⁻ ω, requestIndicator τ n ω ∂iidStream p := by
      apply tsum_congr
      intro n
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hm n).aemeasurable
        (measurable_requestIndicator hτ n).aemeasurable (iidStream_cost_indep_request p g hτ n),
        iidStream_lintegral_coordinate]
    _ = M * ∑' n, ∫⁻ ω, requestIndicator τ n ω ∂iidStream p := ENNReal.tsum_mul_left
    _ = M * ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidStream p := by
      rw [← lintegral_tsum (fun n => (measurable_requestIndicator hτ n).aemeasurable)]
      simp only [tsum_requestIndicator]

end Probability
end ProbabilityPowering

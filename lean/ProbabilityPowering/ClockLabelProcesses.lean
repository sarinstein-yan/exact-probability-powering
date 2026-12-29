import ProbabilityPowering.ClockGridProcesses
import ProbabilityPowering.ProcessIndependence
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

/-! # Independent Poisson label processes on the original clocked oracle -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

theorem finite_times_in_ordered_grid (s : Finset ℝ≥0) :
    ∃ t : ℕ → ℝ≥0, Monotone t ∧ t 0 = 0 ∧ ∀ x ∈ s, ∃ n, t n = x := by
  let S : Finset ℝ≥0 := insert 0 s
  have hS : 0 ∈ S := Finset.mem_insert_self 0 s
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0, hS⟩
  let c : ℕ → Fin S.card := fun n =>
    ⟨min n (S.card - 1), (min_le_right _ _).trans_lt (Nat.sub_lt hcard (by decide))⟩
  let e := S.orderEmbOfFin rfl
  let t : ℕ → ℝ≥0 := fun n => e (c n)
  have hc : Monotone c := by
    intro m n hmn
    exact min_le_min_right _ hmn
  have ht : Monotone t := e.monotone.comp hc
  have hc0 : c 0 = ⟨0, hcard⟩ := by
    apply Fin.ext
    simp only [c, min_eq_left (Nat.zero_le _)]
  have ht0 : t 0 = 0 := by
    change e (c 0) = 0
    rw [hc0]
    change S.orderEmbOfFin rfl ⟨0, hcard⟩ = 0
    rw [Finset.orderEmbOfFin_zero rfl hcard]
    exact le_antisymm (Finset.min'_le S 0 hS) (zero_le _)
  refine ⟨t, ht, ht0, ?_⟩
  intro x hx
  have hxS : x ∈ S := Finset.mem_insert_of_mem hx
  have hxR : x ∈ Set.range e := by
    rw [show Set.range e = (S : Set ℝ≥0) from Finset.range_orderEmbOfFin S rfl]
    exact hxS
  obtain ⟨i, hi⟩ := hxR
  refine ⟨i.val, ?_⟩
  have hci : c i.val = i := by
    apply Fin.ext
    change min i.val (S.card - 1) = i.val
    exact min_eq_left (by have := i.isLt; omega)
  change e (c i.val) = x
  rw [hci, hi]

variable {α : Type*} [DecidableEq α] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

def clockLabelProcess (a : α) (z : (ℕ → α) × (ℕ → ℝ)) (t : ℝ≥0) : ℕ :=
  clockLabelCounts t z a

theorem measurable_clockLabelProcess (a : α) : Measurable (clockLabelProcess a) :=
  measurable_pi_lambda _ (fun t => (measurable_pi_apply a).comp (measurable_clockLabelCounts t))

theorem clockLabelProcesses_finite_independent (p : PMF α) (s : Finset ℝ≥0) :
    iIndepFun (fun a z => s.restrict (clockLabelProcess a z)) (clockedOracleLaw p) := by
  obtain ⟨t, ht, ht0, hs⟩ := finite_times_in_ordered_grid s
  have hex : ∀ u : s, ∃ n : ℕ, t n = u := fun u => hs u u.property
  choose k hk using hex
  let f : (ℕ → ℕ) → s → ℕ := fun c u => c (k u)
  have hf : Measurable f := measurable_pi_lambda _ (fun u => measurable_pi_apply (k u))
  have h := (clockLabelGridProcesses_independent p t ht ht0).comp
    (fun _ => f) (fun _ => hf)
  have he : (fun a : α => f ∘ (fun z n => clockLabelCounts (t n) z a)) =
      (fun a z => s.restrict (clockLabelProcess a z)) := by
    funext a z u
    change clockLabelCounts (t (k u)) z a = clockLabelCounts (u : ℝ≥0) z a
    rw [hk u]
  rw [he] at h
  exact h

theorem clockLabelProcesses_independent (p : PMF α) :
    iIndepFun clockLabelProcess (clockedOracleLaw p) :=
  iIndepFun_of_finite_restrictions (clockedOracleLaw p) clockLabelProcess
    measurable_clockLabelProcess (clockLabelProcesses_finite_independent p)

theorem clockedOracle_labelProcesses_law (p : PMF α) :
    (clockedOracleLaw p).map (fun z a => clockLabelProcess a z) =
      Measure.infinitePi (fun a => (clockedOracleLaw p).map (clockLabelProcess a)) :=
  (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_clockLabelProcess).mp
    (clockLabelProcesses_independent p)

theorem clockLabelProcess_groups_independent (p : PMF α) (S : Set α) :
    IndepFun (fun z => fun a : S => clockLabelProcess (a : α) z)
      (fun z => fun a : ↥(Sᶜ) => clockLabelProcess (a : α) z) (clockedOracleLaw p) :=
  iIndepFun_groups_indep (clockedOracleLaw p) clockLabelProcess measurable_clockLabelProcess
    (clockLabelProcesses_independent p) S

theorem clockLabelProcess_indep_outside (p : PMF α) (a : α) :
    IndepFun (clockLabelProcess a)
      (fun z => fun b : ↥(({a} : Set α)ᶜ) => clockLabelProcess (b : α) z) (clockedOracleLaw p) :=
  (clockLabelProcess_groups_independent p {a}).comp
    (measurable_pi_apply (⟨a, mem_singleton a⟩ : ({a} : Set α))) measurable_id

theorem clockedOracle_poisson_label_processes (p : PMF α) :
    iIndepFun clockLabelProcess (clockedOracleLaw p) ∧
      ∀ t : ℕ → ℝ≥0, Monotone t → t 0 = 0 →
        (clockedOracleLaw p).map
          (fun z => fun v : α × ℕ => clockGridLabelIncrement t v.2 z v.1) =
          Measure.infinitePi (fun v : α × ℕ =>
            poissonMeasure (sourceRates p v.1 * (t (v.2 + 1) - t v.2))) :=
  ⟨clockLabelProcesses_independent p,
    fun t ht ht0 => clockedOracle_gridLabelIncrements_law p t ht ht0⟩

end ProbabilityPowering

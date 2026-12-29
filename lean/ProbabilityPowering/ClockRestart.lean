import ProbabilityPowering.ClockResidual

set_option autoImplicit false

/-! # Restarting the original arrival clock at a deterministic time -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

def clockRestart (n : ℕ) (t : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  clockResidual (t - clockPrefix ξ n) (clockSuffix n ξ)

theorem measurable_clockRestart (n : ℕ) (t : ℝ) : Measurable (clockRestart n t) :=
  measurable_clockResidual_joint.comp
    ((measurable_const.sub (measurable_clockPrefix n)).prodMk (measurable_clockSuffix n))

theorem clockRestart_join (n : ℕ) (t : ℝ) (v : Fin n → ℝ) (η : ℕ → ℝ) :
    clockRestart n t (clockJoin n v η) = clockResidual (t - ∑ i, v i) η := by
  rw [clockRestart, clockPrefix_join, clockSuffix_join]

theorem clockPrefix_suffix (n r : ℕ) (ξ : ℕ → ℝ) :
    clockPrefix (clockSuffix n ξ) r = clockPrefix ξ (n + r) - clockPrefix ξ n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [clockPrefix_succ, ih]
    rw [show n + (r + 1) = (n + r) + 1 by omega, clockPrefix_succ]
    simp only [clockSuffix]
    ring

theorem clockPrefix_residual_succ (t : ℝ) (ξ : ℕ → ℝ) (r : ℕ) :
    clockPrefix (clockResidual t ξ) (r + 1) = clockPrefix ξ (r + 1) - t := by
  induction r with
  | zero => simp [clockPrefix_succ, clockResidual_zero]
  | succ r ih =>
    rw [clockPrefix_succ _ (r + 1), ih, clockResidual_succ, clockPrefix_succ ξ (r + 1)]
    ring

theorem clockPrefix_restart_succ (n r : ℕ) (t : ℝ) (ξ : ℕ → ℝ) :
    clockPrefix (clockRestart n t ξ) (r + 1) = clockPrefix ξ (n + r + 1) - t := by
  rw [clockRestart, clockPrefix_residual_succ, clockPrefix_suffix]
  rw [show n + (r + 1) = n + r + 1 by omega]
  ring

theorem clockRestart_pos {ξ : ℕ → ℝ} (hξ : ∀ r, 0 < ξ r)
    {n : ℕ} {t : ℝ} (ht : t < clockPrefix ξ (n + 1)) :
    ∀ r, 0 < clockRestart n t ξ r := by
  intro r
  cases r with
  | zero =>
    rw [clockRestart, clockResidual_zero]
    simp only [clockSuffix, Nat.add_zero]
    rw [clockPrefix_succ] at ht
    linarith
  | succ r =>
    rw [clockRestart, clockResidual_succ]
    exact hξ _

theorem clockRestart_count_iff {ξ : ℕ → ℝ} (hξ : ∀ r, 0 < ξ r)
    {n : ℕ} {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hn : clockCount ξ t = n) (m : ℕ) :
    clockCount (clockRestart n t ξ) u = m ↔ clockCount ξ (t + u) = n + m := by
  have hw := (clockCount_eq_iff (fun r => (hξ r).le) ht n).mp hn
  have hp := clockRestart_pos hξ hw.2
  rw [← Nat.cast_add]
  rw [clockCount_eq_iff (fun r => (hp r).le) hu m,
    clockCount_eq_iff (fun r => (hξ r).le) (add_nonneg ht hu) (n + m),
    clockPrefix_restart_succ]
  cases m with
  | zero =>
    simp only [clockPrefix_zero, Nat.add_zero]
    constructor
    · rintro ⟨_, hh⟩
      exact ⟨hw.1.trans (le_add_of_nonneg_right hu), by linarith⟩
    · rintro ⟨_, hh⟩
      exact ⟨hu, by linarith⟩
  | succ m =>
    rw [clockPrefix_restart_succ]
    rw [show n + (m + 1) = n + m + 1 by omega]
    constructor <;> rintro ⟨hl, hh⟩ <;> constructor <;> linarith

def clockWindow (n : ℕ) (t : ℝ) : Set (ℕ → ℝ) :=
  {ξ | clockPrefix ξ n ≤ t ∧ t < clockPrefix ξ (n + 1)}

theorem measurableSet_clockWindow (n : ℕ) (t : ℝ) : MeasurableSet (clockWindow n t) :=
  (measurableSet_le (measurable_clockPrefix n) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_clockPrefix (n + 1)))

theorem clockWindow_ae_count {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    clockWindow n t =ᵐ[exponentialClocks] {ξ | clockCount ξ t = n} := by
  apply eventuallyEq_set.mpr
  filter_upwards [exponentialClocks_ae_pos] with ξ hξ
  exact (clockCount_eq_iff (fun r => (hξ r).le) ht n).symm

theorem clockWindow_join_iff (n : ℕ) (t : ℝ) (v : Fin n → ℝ) (η : ℕ → ℝ) :
    clockJoin n v η ∈ clockWindow n t ↔
      (∑ i, v i) ≤ t ∧ t - ∑ i, v i < η 0 := by
  change clockPrefix (clockJoin n v η) n ≤ t ∧
    t < clockPrefix (clockJoin n v η) (n + 1) ↔ _
  rw [clockPrefix_succ, clockPrefix_join]
  simp only [clockJoin, lt_self_iff_false, ↓reduceDIte, Nat.sub_self]
  constructor <;> rintro ⟨hl, hh⟩ <;> exact ⟨hl, by linarith⟩

end ProbabilityPowering

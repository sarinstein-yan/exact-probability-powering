import ProbabilityPowering.ClockDivergence
import ProbabilityPowering.ClockCost

set_option autoImplicit false

/-!
# Counting arrivals in the common clock process

The count is the first index whose next arrival is later than the time t.
It is infinity if no such index exists; valid exponential clock paths have
finite counts at every finite time. Inequalities include arrivals exactly at t.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Filter Set
open scoped ENNReal Classical

def clockCount (ξ : ℕ → ℝ) (t : ℝ) : WithTop ℕ :=
  if h : ∃ n, t < clockPrefix ξ (n + 1) then (Nat.find h : ℕ) else ⊤

theorem clockCount_le_iff_exists (ξ : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    clockCount ξ t ≤ n ↔ ∃ r, r ≤ n ∧ t < clockPrefix ξ (r + 1) := by
  unfold clockCount
  split_ifs with h
  · norm_cast
    constructor
    · exact fun hn => ⟨Nat.find h, hn, Nat.find_spec h⟩
    · rintro ⟨r, hr, ht⟩
      exact (Nat.find_min' h ht).trans hr
  · have hn : ¬ ∃ r, r ≤ n ∧ t < clockPrefix ξ (r + 1) :=
      fun ⟨r, _, ht⟩ => h ⟨r, ht⟩
    simp [hn]

theorem measurableSet_clockCount_le (t : ℝ) (n : ℕ) :
    MeasurableSet {ξ : ℕ → ℝ | clockCount ξ t ≤ n} := by
  have he : {ξ : ℕ → ℝ | clockCount ξ t ≤ n} =
      ⋃ r : ℕ, ⋃ _ : r ≤ n, {ξ | t < clockPrefix ξ (r + 1)} := by
    ext ξ
    simp [clockCount_le_iff_exists]
  rw [he]
  exact MeasurableSet.iUnion (fun r => MeasurableSet.iUnion (fun _ =>
    measurableSet_lt measurable_const (measurable_clockPrefix (r + 1))))

theorem measurable_clockCountENNReal (t : ℝ) :
    Measurable (fun ξ : ℕ → ℝ => ENat.toENNReal (clockCount ξ t)) := by
  have hm (n : ℕ) : Measurable (requestIndicator (fun ξ => clockCount ξ t) n) := by
    have hs : MeasurableSet {ξ : ℕ → ℝ | (n : WithTop ℕ) < clockCount ξ t} := by
      simpa only [Set.compl_setOf, not_le] using (measurableSet_clockCount_le t n).compl
    exact Measurable.ite hs measurable_const measurable_const
  simpa only [tsum_requestIndicator] using Measurable.ennreal_tsum hm

theorem measurableSet_clockCount_eq (t : ℝ) (n : ℕ) :
    MeasurableSet {ξ : ℕ → ℝ | clockCount ξ t = n} := by
  have he : {ξ : ℕ → ℝ | clockCount ξ t = n} =
      {ξ | ENat.toENNReal (clockCount ξ t) = ENat.toENNReal (n : WithTop ℕ)} := by
    ext ξ
    exact ENat.toENNReal_inj.symm
  rw [he]
  exact measurableSet_eq_fun (measurable_clockCountENNReal t) measurable_const

theorem clockCount_le_iff {ξ : ℕ → ℝ} (hξ : ∀ r, 0 ≤ ξ r) (t : ℝ) (n : ℕ) :
    clockCount ξ t ≤ n ↔ t < clockPrefix ξ (n + 1) := by
  unfold clockCount
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      exact (Nat.find_spec h).trans_le (clockPrefix_mono hξ (Nat.add_le_add_right hn 1))
    · exact fun hn => Nat.find_min' h hn
  · have hn : ¬ t < clockPrefix ξ (n + 1) := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem clockCount_ge_iff {ξ : ℕ → ℝ} (hξ : ∀ r, 0 ≤ ξ r) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : (n : WithTop ℕ) ≤ clockCount ξ t ↔ clockPrefix ξ n ≤ t := by
  cases n with
  | zero => simp [clockPrefix_zero, ht]
  | succ n =>
    have he : ((n + 1 : ℕ) : WithTop ℕ) = (n : WithTop ℕ) + 1 := by norm_cast
    rw [he]
    rw [ENat.add_one_le_iff (ENat.coe_ne_top n), lt_iff_not_ge, clockCount_le_iff hξ, not_lt]

theorem clockCount_eq_iff {ξ : ℕ → ℝ} (hξ : ∀ r, 0 ≤ ξ r) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) : clockCount ξ t = n ↔ clockPrefix ξ n ≤ t ∧ t < clockPrefix ξ (n + 1) := by
  constructor
  · intro hn
    exact ⟨(clockCount_ge_iff hξ ht n).mp (le_of_eq hn.symm),
      (clockCount_le_iff hξ t n).mp (le_of_eq hn)⟩
  · rintro ⟨hn, hn1⟩
    exact le_antisymm ((clockCount_le_iff hξ t n).mpr hn1) ((clockCount_ge_iff hξ ht n).mpr hn)

theorem clockCount_finite {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) (t : ℝ) : clockCount ξ t ≠ ⊤ := by
  rw [clockCount, dif_pos (hξ.exists_after t)]
  simp

theorem clockCount_exists_eq {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) (t : ℝ) :
    ∃ n : ℕ, clockCount ξ t = n := by
  refine ⟨Nat.find (hξ.exists_after t), ?_⟩
  rw [clockCount, dif_pos (hξ.exists_after t)]

theorem exponentialClocks_ae_count_finite :
    ∀ᵐ ξ ∂exponentialClocks, ∀ t : ℝ, clockCount ξ t ≠ ⊤ := by
  filter_upwards [exponentialClocks_ae_valid] with ξ hξ
  exact clockCount_finite hξ

theorem clockCount_prefix_comparison {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) {t : ℝ} (ht : 0 ≤ t)
    {m n : ℕ} (hn : clockCount ξ t = n) :
    t < clockPrefix ξ m ↔ n < m := by
  have hc := (clockCount_ge_iff (fun r => (hξ.1 r).le) ht m)
  rw [hn] at hc
  have hmn : ((m : WithTop ℕ) ≤ (n : WithTop ℕ)) ↔ m ≤ n := by norm_cast
  rw [hmn] at hc
  exact not_le.symm.trans (hc.not.symm.trans not_le)

variable {α : Type*} [DecidableEq α]

theorem clockedCollision_survives_iff (k : ℕ) (ω : ℕ → α) {ξ : ℕ → ℝ} (hξ : ValidClocks ξ)
    {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (hJ : collisionTime k ω = m) (hN : clockCount ξ t = n) :
    ENNReal.ofReal t < clockedCollisionTime k (ω, ξ) ↔
      ∀ a, (samples ω n).count a < k := by
  rw [clockedCollisionTime, clockedTime_of_eq_prefix _ (ω, ξ) m hJ (fun r => (hξ.1 r).le)]
  have hreal : ENNReal.ofReal t < ENNReal.ofReal (clockPrefix ξ m) ↔ t < clockPrefix ξ m :=
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
  rw [hreal, clockCount_prefix_comparison hξ ht hN]
  have hj : (collisionTime k ω ≤ n) ↔ m ≤ n := by rw [hJ]; norm_cast
  rw [← not_le, ← hj, collisionTime_le_iff]
  simp only [not_exists, not_le]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem clockedCollision_ae_survives_iff (p : PMF α) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂clockedOracleLaw p, ∃ n : ℕ, clockCount z.2 t = n ∧
      (ENNReal.ofReal t < clockedCollisionTime k z ↔ ∀ a, (samples z.1 n).count a < k) := by
  have hclock : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  filter_upwards [hclock, clockedCollisionTime_ae_prefix p k] with z hξ hz
  obtain ⟨m, hJ, _, _⟩ := hz
  obtain ⟨n, hN⟩ := clockCount_exists_eq hξ t
  exact ⟨n, hN, clockedCollision_survives_iff k z.1 hξ ht hJ hN⟩

end ProbabilityPowering

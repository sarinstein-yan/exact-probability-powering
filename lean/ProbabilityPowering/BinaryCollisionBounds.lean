import ProbabilityPowering.BinaryBoundary
import ProbabilityPowering.UniformMapFirst

set_option autoImplicit false

/-! # Actual binary collision bounds and finite tail sums

The ambient universe remains countable and may contain zero-mass labels.
Pathwise bounds apply to every stream taking values in the two chosen labels.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α]

theorem list_length_eq_binary_counts (w : List α) (a b : α) (hab : a ≠ b)
    (hw : ∀ x ∈ w, x = a ∨ x = b) : w.length = w.count a + w.count b := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hw' : ∀ y ∈ w, y = a ∨ y = b := fun y hy => hw y (by simp [hy])
    have h := ih hw'
    rcases hw x (by simp) with rfl | rfl
    · simp only [List.length_cons, List.count_cons, beq_iff_eq, hab,
        if_true, if_false]
      omega
    · simp only [List.length_cons, List.count_cons, beq_iff_eq, Ne.symm hab,
        if_true, if_false]
      omega

theorem collisionTime_ge_threshold (k : ℕ) (ω : ℕ → α) :
    (k : WithTop ℕ) ≤ collisionTime k ω := by
  cases ht : collisionTime k ω with
  | top => simp
  | coe n =>
    have hn : collisionTime k ω ≤ (n : ℕ) := le_of_eq ht
    obtain ⟨a, ha⟩ := (collisionTime_le_iff ω k n).mp hn
    have hle : (samples ω n).count a ≤ n := by
      simpa only [samples_length] using (List.count_le_length (a := a) (l := samples ω n))
    exact WithTop.coe_le_coe.mpr (ha.trans hle)

theorem collisionTime_binary_le (k : ℕ) (hk : 0 < k) (ω : ℕ → α)
    (a b : α) (hab : a ≠ b) (hω : ∀ n, ω n = a ∨ ω n = b) :
    collisionTime k ω ≤ (2 * k - 1 : ℕ) := by
  apply (collisionTime_le_iff ω k (2 * k - 1)).mpr
  have hw : ∀ x ∈ samples ω (2 * k - 1), x = a ∨ x = b := by
    intro x hx
    simp only [samples, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hω i
  have hc := list_length_eq_binary_counts (samples ω (2 * k - 1)) a b hab hw
  rw [samples_length] at hc
  by_cases ha : k ≤ (samples ω (2 * k - 1)).count a
  · exact ⟨a, ha⟩
  · exact ⟨b, by omega⟩

section Probability
variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] in
theorem binary_collisionTime_bounds_ae (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    ∀ᵐ ω ∂iidStream p,
      (k : WithTop ℕ) ≤ collisionTime k ω ∧ collisionTime k ω ≤ (2 * k - 1 : ℕ) := by
  filter_upwards [iidStream_ae_mem_support p] with ω hω
  exact ⟨collisionTime_ge_threshold k ω, collisionTime_binary_le k hk ω a b hab
    (fun n => hp (ω n) (hω n))⟩

theorem meanCollisionTime_ge_threshold (p : PMF α) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) ≤ meanCollisionTime p k := by
  have h : (k : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p := by
    calc
      _ = ∫⁻ _ω, (k : ℝ≥0∞) ∂iidStream p := by simp
      _ ≤ _ := lintegral_mono (fun ω => by
        simpa only [ENat.toENNReal_coe] using
          ENat.toENNReal_mono (collisionTime_ge_threshold k ω))
  have hr := ENNReal.toReal_mono (collisionTime_mean_ne_top p hk) h
  simpa only [ENNReal.toReal_natCast, meanCollisionTime] using hr

theorem binary_meanCollisionTime_bounds (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    (k : ℝ) ≤ meanCollisionTime p k ∧ meanCollisionTime p k ≤ ((2 * k - 1 : ℕ) : ℝ) := by
  refine ⟨meanCollisionTime_ge_threshold p k hk, ?_⟩
  have h : (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) ≤
      ((2 * k - 1 : ℕ) : ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ _ω, ((2 * k - 1 : ℕ) : ℝ≥0∞) ∂iidStream p := by
        apply lintegral_mono_ae
        filter_upwards [binary_collisionTime_bounds_ae p k hk a b hab hp] with ω hω
        simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono hω.2
      _ = _ := by simp
  simpa only [ENNReal.toReal_natCast, meanCollisionTime] using
    ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h

theorem collisionTime_mean_eq_tsum_tail (p : PMF α) (k : ℕ) :
    (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) =
      ∑' n : ℕ, iidStream p {ω | (n : WithTop ℕ) < collisionTime k ω} := by
  simp_rw [← tsum_requestIndicator (collisionTime k)]
  rw [lintegral_tsum (fun n =>
    (measurable_requestIndicator (collisionTime_isStoppingTime k) n).aemeasurable)]
  apply tsum_congr
  intro n
  have he : requestIndicator (collisionTime (α := α) k) n =
      ({ω : ℕ → α | (n : WithTop ℕ) < collisionTime k ω}).indicator
        (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    simp [requestIndicator, Set.indicator]
  rw [he, lintegral_indicator_const (measurableSet_collisionTime_gt k n) 1, one_mul]

omit [Countable α] [MeasurableSingletonClass α] in
theorem collisionTime_tail_one_of_lt (p : PMF α) (k n : ℕ) (hn : n < k) :
    iidStream p {ω | (n : WithTop ℕ) < collisionTime k ω} = 1 := by
  have he : {ω : ℕ → α | (n : WithTop ℕ) < collisionTime k ω} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact lt_of_lt_of_le (by exact_mod_cast hn) (collisionTime_ge_threshold k ω)
  rw [he, measure_univ]

omit [Countable α] in
theorem binary_collisionTime_tail_zero (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b)
    (n : ℕ) (hn : 2 * k - 1 ≤ n) :
    iidStream p {ω | (n : WithTop ℕ) < collisionTime k ω} = 0 := by
  have hle : ∀ᵐ ω ∂iidStream p, collisionTime k ω ≤ (n : ℕ) := by
    filter_upwards [binary_collisionTime_bounds_ae p k hk a b hab hp] with ω hω
    exact hω.2.trans (by exact_mod_cast hn)
  simpa only [not_le] using ae_iff.mp hle

theorem binary_meanCollisionTime_eq_sum (p : PMF α) (k : ℕ) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    meanCollisionTime p k =
      ∑ j ∈ Finset.range (2 * k - 1),
        (iidStream p {ω | (j : WithTop ℕ) < collisionTime k ω}).toReal := by
  rw [meanCollisionTime, collisionTime_mean_eq_tsum_tail,
    tsum_eq_sum (s := Finset.range (2 * k - 1))]
  · exact ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)
  · intro n hn
    exact binary_collisionTime_tail_zero p k hk a b hab hp n
      (by simpa only [Finset.mem_range, not_lt] using hn)

end Probability
end ProbabilityPowering

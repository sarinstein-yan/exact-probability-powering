import ProbabilityPowering.CollisionKernel
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

set_option autoImplicit false

/-!
# IID sample streams and finite observation events

The coordinates of the infinite product measure are the oracle observations.
Finite words have exactly their product probability; a positive-mass label
occurs infinitely often, which will imply finiteness of every collision block.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {α : Type*}

def samples (ω : ℕ → α) (n : ℕ) : List α :=
  List.ofFn (fun i : Fin n => ω i)

@[simp] theorem samples_length (ω : ℕ → α) (n : ℕ) :
    (samples ω n).length = n := by simp [samples]

@[simp] theorem samples_zero (ω : ℕ → α) : samples ω 0 = [] := rfl

theorem samples_succ (ω : ℕ → α) (n : ℕ) :
    samples ω (n + 1) = samples ω n ++ [ω n] := by
  exact List.ofFn_succ_last

@[simp] theorem samples_getElem (ω : ℕ → α) (n i : ℕ) (hi : i < n) :
    (samples ω n)[i]'(by simpa using hi) = ω i := by simp [samples]

def prefixEvent (w : List α) : Set (ℕ → α) :=
  {ω | ∀ i (hi : i < w.length), ω i = w[i]}

theorem mem_prefixEvent_iff (ω : ℕ → α) (w : List α) :
    ω ∈ prefixEvent w ↔ samples ω w.length = w := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simpa [samples] using h i hi'
  · intro h i hi
    have he := congrArg (fun l : List α => l[i]?) h
    simpa [samples, hi] using he

theorem prefixEvent_eq_pi (w : List α) :
    prefixEvent w = Set.pi (Finset.range w.length)
      (fun i => if h : i < w.length then {w[i]} else Set.univ) := by
  ext ω
  simp +contextual [prefixEvent, Set.mem_pi]

variable [DecidableEq α]

theorem samples_count_mono (ω : ℕ → α) (a : α) :
    Monotone (fun n => (samples ω n).count a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [samples_succ, List.count_append]
  omega

theorem exists_count_ge_of_frequently (ω : ℕ → α) (a : α)
    (h : ∃ᶠ n in atTop, ω n = a) (k : ℕ) :
    ∃ n, k ≤ (samples ω n).count a := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hmn, hn⟩ := frequently_atTop.mp h m
    refine ⟨n + 1, ?_⟩
    have hc := samples_count_mono ω a hmn
    dsimp at hc
    simp only [samples_succ, List.count_append, hn, List.count_singleton_self]
    omega

section Probability

variable [MeasurableSpace α] [MeasurableSingletonClass α]

def iidStream (p : PMF α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

instance (p : PMF α) : IsProbabilityMeasure (iidStream p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => p.toMeasure)))

omit [DecidableEq α] in
theorem measurableSet_prefixEvent (w : List α) : MeasurableSet (prefixEvent w) := by
  rw [prefixEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi
    simpa only [dif_pos hi] using measurableSet_singleton w[i])

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem wordWeight_eq_prod_get (p : α → ℝ≥0∞) (w : List α) :
    wordWeight p w = ∏ i : Fin w.length, p (w.get i) := by
  have hw : wordWeight p w = (w.map p).prod := by
    induction w with
    | nil => simp
    | cons a w ih => simp [ih]
  calc
    wordWeight p w = (w.map p).prod := hw
    _ = (List.ofFn (fun i => p (w.get i))).prod := by
      change _ = (List.ofFn (p ∘ w.get)).prod
      rw [← List.map_ofFn, List.ofFn_get]
    _ = _ := List.prod_ofFn

omit [DecidableEq α] in
theorem iidStream_prefixEvent (p : PMF α) (w : List α) :
    iidStream p (prefixEvent w) = wordWeight p w := by
  rw [prefixEvent_eq_pi, iidStream, Measure.infinitePi_pi]
  · rw [wordWeight_eq_prod_get, Finset.prod_fin_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i < w.length := Finset.mem_range.mp hi
    simp [hi', p.toMeasure_apply_singleton]
  · intro i hi
    have hi' : i < w.length := Finset.mem_range.mp hi
    simpa only [dif_pos hi'] using measurableSet_singleton w[i]

omit [DecidableEq α] in
theorem iidStream_eval (p : PMF α) (n : ℕ) (a : α) :
    iidStream p {ω | ω n = a} = p a := by
  change iidStream p ((fun ω : ℕ → α => ω n) ⁻¹' {a}) = p a
  rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton a),
    iidStream, Measure.infinitePi_map_eval, p.toMeasure_apply_singleton]
  exact measurableSet_singleton a

omit [DecidableEq α] [MeasurableSingletonClass α] in
theorem iidStream_independent (p : PMF α) :
    iIndepFun (fun n (ω : ℕ → α) => ω n) (iidStream p) :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

omit [DecidableEq α] in
theorem iidStream_ae_frequently (p : PMF α) (a : α) (ha : p a ≠ 0) :
    ∀ᵐ ω ∂iidStream p, ∃ᶠ n in atTop, ω n = a := by
  let E : ℕ → Set (ℕ → α) := fun n => {ω | ω n = a}
  have hm : ∀ n, MeasurableSet (E n) := fun n =>
    (measurableSet_singleton a).preimage (measurable_pi_apply n)
  have hind : iIndepSet E (iidStream p) := by
    apply (iIndepSet_iff_meas_biInter hm).mpr
    intro s
    exact (iidStream_independent p).measure_inter_preimage_eq_mul s
      (sets := fun _ => {a}) (fun _ _ => measurableSet_singleton a)
  have hsum : (∑' n, iidStream p (E n)) = ∞ := by
    simp only [E, iidStream_eval]
    exact ENNReal.tsum_const_eq_top_of_ne_zero ha
  have hbc := measure_limsup_eq_one hm hind hsum
  have hae : ∀ᵐ ω ∂iidStream p, ω ∈ limsup E atTop :=
    (ae_iff_prob_eq_one (by measurability)).mpr hbc
  filter_upwards [hae] with ω hω
  simpa only [E, Set.mem_setOf_eq] using
    (mem_limsup_iff_frequently_mem (s := E) (a := ω)).mp hω

theorem iidStream_ae_reaches (p : PMF α) (k : ℕ) :
    ∀ᵐ ω ∂iidStream p, ∃ n a, k ≤ (samples ω n).count a := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  filter_upwards [iidStream_ae_frequently p a ha] with ω hω
  obtain ⟨n, hn⟩ := exists_count_ge_of_frequently ω a hω k
  exact ⟨n, a, hn⟩

omit [DecidableEq α] in
theorem iidStream_ae_mem_support (p : PMF α) :
    ∀ᵐ ω ∂iidStream p, ∀ n, ω n ∈ p.support := by
  apply ae_all_iff.mpr
  intro n
  have hs : MeasurableSet p.support := p.support_countable.measurableSet
  have hm : MeasurableSet {ω : ℕ → α | ω n ∈ p.support} :=
    hs.preimage (measurable_pi_apply n)
  apply (mem_ae_iff_prob_eq_one hm).mpr
  change iidStream p ((fun ω : ℕ → α => ω n) ⁻¹' p.support) = 1
  rw [← Measure.map_apply (measurable_pi_apply n) hs, iidStream,
    Measure.infinitePi_map_eval]
  exact (p.toMeasure_apply_eq_one_iff hs).mpr Set.Subset.rfl

end Probability
end ProbabilityPowering

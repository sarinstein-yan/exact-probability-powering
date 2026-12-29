import ProbabilityPowering.BinaryWalk
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false

/-! # Finite-prefix laws and actual stopping-cost bounds for the binary walk -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Classical ENNReal

local instance : MeasurableSpace (List (Fin 2)) := ⊤

def binaryWalkLaw (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    PMF (Fin (L + 1)) := (iidList p n).map (binaryWalkRun L i)

theorem binaryWalkLaw_actual (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    (iidStream p).map (fun ω => binaryWalkPosition L i ω n) =
      (binaryWalkLaw p L i n).toMeasure := by
  rw [binaryWalkLaw, ← PMF.toMeasure_map (binaryWalkRun L i) (iidList p n)
    (measurable_of_countable _)]
  rw [← iidStream_samples_law p n,
    Measure.map_map (measurable_of_countable _) (measurable_samples_top n)]
  rfl

@[simp] theorem binaryWalkLaw_zero (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkLaw p L i 0 = PMF.pure i := by
  change ((PMF.pure ([] : List (Fin 2))).map (binaryWalkRun L i)) = PMF.pure i
  rw [PMF.pure_map]
  rfl

theorem binaryWalkLaw_succ (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    binaryWalkLaw p L i (n + 1) =
      p.bind (fun x => binaryWalkLaw p L (binaryWalkStep L i x) n) := by
  simp only [binaryWalkLaw, iidList, PMF.map_bind, PMF.map_comp,
    Function.comp_def, binaryWalkRun_cons]

theorem binaryWalkLaw_add (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n m : ℕ) :
    binaryWalkLaw p L i (n + m) =
      (binaryWalkLaw p L i n).bind (fun j => binaryWalkLaw p L j m) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, binaryWalkLaw_succ,
      binaryWalkLaw_succ, PMF.bind_bind]
    congr 1
    funext x
    exact ih _

theorem binaryWalkLaw_boundary (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) (n : ℕ) : binaryWalkLaw p L i n = PMF.pure i := by
  have h : binaryWalkRun L i = fun _ => i := funext (binaryWalkRun_boundary L i hi)
  rw [binaryWalkLaw, h]
  exact PMF.map_const _ _

def binaryWalkTail (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) : ℝ≥0∞ :=
  iidStream p {ω | (n : WithTop ℕ) < binaryWalkTime L i ω}

theorem binaryWalkTail_prefix (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    binaryWalkTail p L i n =
      (binaryWalkLaw p L i n).toMeasure {j | ¬ binaryWalkBoundary L j} := by
  rw [← binaryWalkLaw_actual, Measure.map_apply (measurable_binaryWalkPosition L i n)
    (Set.to_countable _).measurableSet]
  change iidStream p _ = iidStream p _
  congr 1
  ext ω
  exact binaryWalkTime_gt_iff L i ω n

@[simp] theorem binaryWalkTail_zero (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkTail p L i 0 = if binaryWalkBoundary L i then 0 else 1 := by
  rw [binaryWalkTail_prefix, binaryWalkLaw_zero,
    PMF.toMeasure_pure_apply _ _ (Set.to_countable _).measurableSet]
  simp only [Set.mem_setOf_eq]
  split_ifs <;> simp_all

theorem binaryWalkTail_succ (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    binaryWalkTail p L i (n + 1) =
      ∑ x : Fin 2, p x * binaryWalkTail p L (binaryWalkStep L i x) n := by
  simp only [binaryWalkTail_prefix, binaryWalkLaw_succ,
    PMF.toMeasure_bind_apply _ _ _ (Set.to_countable _).measurableSet, tsum_fintype]

theorem binaryWalkTail_le_one (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) (n : ℕ) :
    binaryWalkTail p L i n ≤ 1 := prob_le_one

theorem binaryWalkTail_antitone (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    Antitone (binaryWalkTail p L i) := by
  intro n m hnm
  exact measure_mono (fun ω hω => (WithTop.coe_le_coe.mpr hnm).trans_lt hω)

def binaryWalkMean (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (binaryWalkTime L i ω) ∂iidStream p

theorem binaryWalkMean_eq_tsum_tail (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkMean p L i = ∑' n, binaryWalkTail p L i n := by
  rw [binaryWalkMean]
  simp_rw [← tsum_requestIndicator (binaryWalkTime L i)]
  rw [lintegral_tsum (fun n =>
    (measurable_requestIndicator (binaryWalkTime_isStoppingTime L i) n).aemeasurable)]
  apply tsum_congr
  intro n
  have he : requestIndicator (binaryWalkTime L i) n =
      {ω | (n : WithTop ℕ) < binaryWalkTime L i ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    simp [requestIndicator, Set.indicator]
  rw [he, lintegral_indicator_const (measurableSet_binaryWalkTime_tail L i n) 1, one_mul]
  rfl

theorem binaryWalkMean_first_step (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    binaryWalkMean p L i = (if binaryWalkBoundary L i then 0 else 1) +
      ∑ x : Fin 2, p x * binaryWalkMean p L (binaryWalkStep L i x) := by
  rw [binaryWalkMean_eq_tsum_tail, tsum_eq_zero_add' ENNReal.summable,
    binaryWalkTail_zero]
  congr 1
  simp_rw [binaryWalkTail_succ]
  have he (n : ℕ) : (∑ x : Fin 2, p x * binaryWalkTail p L (binaryWalkStep L i x) n) =
      ∑' x : Fin 2, p x * binaryWalkTail p L (binaryWalkStep L i x) n :=
    (tsum_fintype _).symm
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, ← binaryWalkMean_eq_tsum_tail]
  exact tsum_fintype _

theorem binaryWalkMean_boundary (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) : binaryWalkMean p L i = 0 := by
  simp only [binaryWalkMean, binaryWalkTime_boundary L i hi,
    ENat.toENNReal_zero, lintegral_zero]

theorem binaryWalkMean_le_superSolution (p : PMF (Fin 2)) (L : ℕ)
    (V : Fin (L + 1) → ℝ≥0∞)
    (hV : ∀ i, (if binaryWalkBoundary L i then 0 else 1) +
      ∑ x : Fin 2, p x * V (binaryWalkStep L i x) ≤ V i) (i : Fin (L + 1)) :
    binaryWalkMean p L i ≤ V i := by
  have hs : ∀ n i, ∑ j ∈ Finset.range n, binaryWalkTail p L i j ≤ V i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [Finset.sum_range_succ', binaryWalkTail_zero]
      simp_rw [binaryWalkTail_succ]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [add_comm]
      exact (add_le_add_right (Finset.sum_le_sum (fun x _ =>
        mul_le_mul_right (ih (binaryWalkStep L i x)) (p x))) _).trans (hV i)
  rw [binaryWalkMean_eq_tsum_tail]
  exact ENNReal.tsum_le_of_sum_range_le (fun n => hs n i)

end ProbabilityPowering

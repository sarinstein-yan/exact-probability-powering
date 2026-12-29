import ProbabilityPowering.RemainingMapTime

set_option autoImplicit false

/-! # Exact first-step equation for the actual remaining map mean

Finite IID prefix laws justify the tail recursion; Tonelli then gives the
first-step expectation equation without assuming the desired recursion.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Countable α] {k : ℕ}

local instance remainingMeanListMeasurable : MeasurableSpace (List (CollisionBlock α k)) := ⊤

def remainingMapTail (p : PMF α) (hk : 0 < k) (S : Finset α) (n : ℕ) : ℝ≥0∞ :=
  iidStream (collisionBlockLaw p k hk) {σ | (n : WithTop ℕ) < remainingMapTime S σ}

theorem remainingMapTail_prefix (p : PMF α) (hk : 0 < k) (S : Finset α) (n : ℕ) :
    remainingMapTail p hk S n = (iidList (collisionBlockLaw p k hk) n).toOuterMeasure
      {w | 1 < (CollisionMap.forwardImage S (w.map CollisionBlock.toCollisionMap)).card} := by
  have he : {σ : ℕ → CollisionBlock α k | (n : WithTop ℕ) < remainingMapTime S σ} =
      (fun σ => samples σ n) ⁻¹'
        {w | 1 < (CollisionMap.forwardImage S (w.map CollisionBlock.toCollisionMap)).card} := by
    ext σ
    exact remainingMapTime_gt_iff S σ n
  rw [remainingMapTail, he,
    ← Measure.map_apply (measurable_samples_top n) MeasurableSpace.measurableSet_top,
    iidStream_samples_law,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]

theorem remainingMapTail_zero (p : PMF α) (hk : 0 < k) (S : Finset α) :
    remainingMapTail p hk S 0 = if 1 < S.card then 1 else 0 := by
  rw [remainingMapTail_prefix, iidList, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_setOf_eq, List.map_nil, CollisionMap.forwardImage]
  split_ifs <;> rfl

theorem remainingMapTail_succ (p : PMF α) (hk : 0 < k) (S : Finset α) (n : ℕ) :
    remainingMapTail p hk S (n + 1) = ∑' B : CollisionBlock α k,
      (collisionBlockLaw p k hk) B * remainingMapTail p hk (S.image B.toCollisionMap.eval) n := by
  rw [remainingMapTail_prefix, iidList, PMF.toOuterMeasure_bind_apply]
  apply tsum_congr
  intro B
  rw [PMF.toOuterMeasure_map_apply, remainingMapTail_prefix]
  rfl

theorem remainingMapMean_first_step (p : PMF α) (hk : 0 < k) (S : Finset α) :
    remainingMapMean p hk S = (if 1 < S.card then 1 else 0) +
      ∑' B : CollisionBlock α k, (collisionBlockLaw p k hk) B *
        remainingMapMean p hk (S.image B.toCollisionMap.eval) := by
  have he : (∑' n, remainingMapTail p hk S n) = remainingMapTail p hk S 0 +
      ∑' n, remainingMapTail p hk S (n + 1) := tsum_eq_zero_add' ENNReal.summable
  rw [remainingMapMean_eq_tsum_tail]
  change (∑' n, remainingMapTail p hk S n) = _
  rw [he, remainingMapTail_zero]
  congr 1
  simp_rw [remainingMapTail_succ]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro B
  rw [ENNReal.tsum_mul_left, remainingMapMean_eq_tsum_tail]
  rfl

omit [DecidableEq α] [Countable α] in
/-- Push forward an arbitrary nonnegative observable under an actual PMF. -/
theorem pmf_tsum_map_observable {β γ : Type*} (p : PMF β) (f : β → γ) (g : γ → ℝ≥0∞) :
    (∑' b, p b * g (f b)) = ∑' c, p.map f c * g c := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  symm
  rw [tsum_eq_single (f b)]
  · simp
  · intro c hc
    rw [if_neg hc, zero_mul]

end ProbabilityPowering

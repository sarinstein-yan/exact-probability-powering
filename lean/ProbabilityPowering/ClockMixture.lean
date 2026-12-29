import ProbabilityPowering.PoissonArrivals

set_option autoImplicit false

/-!
# The actual clocked collision survival probability as a Poisson mixture

Conditioning on the independent clock's finite arrival count preserves the
original IID label-prefix law. The resulting series concerns the constructed
clock process and original collision stopping index.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem collisionTime_gt_iff (k n : ℕ) (ω : ℕ → α) :
    (n : WithTop ℕ) < collisionTime k ω ↔ ∀ a, (samples ω n).count a < k := by
  rw [lt_iff_not_ge, collisionTime_le_iff]
  simp only [not_exists, not_le]

theorem measurableSet_collisionTime_gt (k n : ℕ) :
    MeasurableSet {ω : ℕ → α | (n : WithTop ℕ) < collisionTime k ω} := by
  simpa only [Set.compl_setOf, not_le] using
    (measurableSet_of_filtration (collisionTime_isStoppingTime (α := α) k n)).compl

theorem clockedCollision_survival_poisson (p : PMF α) (k : ℕ) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedCollisionTime k z} =
      ∑' n : ℕ, poissonPMF t n * iidStream p {ω | (n : WithTop ℕ) < collisionTime k ω} := by
  let E : ℕ → Set ((ℕ → α) × (ℕ → ℝ)) := fun n =>
    {ω | (n : WithTop ℕ) < collisionTime k ω} ×ˢ {ξ | clockCount ξ t = n}
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_collisionTime_gt k n).prod (measurableSet_clockCount_eq t n)
  have hd : Pairwise (fun m n => Disjoint (E m) (E n)) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro z hzm hzn
    have he : (m : WithTop ℕ) = (n : WithTop ℕ) := hzm.2.symm.trans hzn.2
    exact hmn (by exact_mod_cast he)
  have he : {z | ENNReal.ofReal t < clockedCollisionTime k z} =ᵐ[clockedOracleLaw p] ⋃ n, E n := by
    apply eventuallyEq_set.mpr
    filter_upwards [clockedCollision_ae_survives_iff p k t.coe_nonneg] with z hz
    obtain ⟨n, hn, hsurv⟩ := hz
    constructor
    · intro ht
      exact Set.mem_iUnion.mpr ⟨n, (collisionTime_gt_iff k n z.1).mpr (hsurv.mp ht), hn⟩
    · intro hz
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hz
      have hmn : m = n := by
        have h' : (m : WithTop ℕ) = (n : WithTop ℕ) := hm.2.symm.trans hn
        exact_mod_cast h'
      subst m
      exact hsurv.mpr ((collisionTime_gt_iff k n z.1).mp hm.1)
  rw [measure_congr he, measure_iUnion hd hm]
  apply tsum_congr
  intro n
  change (iidStream p).prod exponentialClocks
    ({ω | (n : WithTop ℕ) < collisionTime k ω} ×ˢ {ξ | clockCount ξ t = n}) = _
  rw [Measure.prod_prod, exponentialClocks_count_mass]
  exact mul_comm _ _

end ProbabilityPowering

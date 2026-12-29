import ProbabilityPowering.ClockRestartLaw

set_option autoImplicit false

/-! # The observed clock history and the independent future stream -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

def arrivalNumber (t : ℝ) (ξ : ℕ → ℝ) : ℕ := ENat.toNat (clockCount ξ t)

theorem measurable_arrivalNumber (t : ℝ) : Measurable (arrivalNumber t) :=
  (measurable_of_countable ENat.toNat).comp (measurable_clockCount t)

def clockHistoryOf (n : ℕ) (v : Fin n → ℝ) : ℕ × (ℕ → ℝ) :=
  (n, clockJoin n v (fun _ => 0))

theorem measurable_clockHistoryOf (n : ℕ) : Measurable (clockHistoryOf n) :=
  measurable_const.prodMk ((measurable_clockJoin n).comp
    (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : Fin n → ℝ => fun _ : ℕ => (0 : ℝ)))))

def clockHistory (t : ℝ) (ξ : ℕ → ℝ) : ℕ × (ℕ → ℝ) :=
  clockHistoryOf (arrivalNumber t ξ) (clockVector (arrivalNumber t ξ) ξ)

def clockRestartAtTime (t : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  clockRestart (arrivalNumber t ξ) t ξ

theorem measurable_clockHistory (t : ℝ) : Measurable (clockHistory t) := by
  have h : Measurable (fun z : ℕ × (ℕ → ℝ) => clockHistoryOf z.1 (clockVector z.1 z.2)) :=
    measurable_from_prod_countable_right
      (fun n => (measurable_clockHistoryOf n).comp (measurable_clockVector n))
  exact h.comp ((measurable_arrivalNumber t).prodMk measurable_id)

theorem measurable_clockRestartAtTime (t : ℝ) : Measurable (clockRestartAtTime t) := by
  have h : Measurable (fun z : ℕ × (ℕ → ℝ) => clockRestart z.1 t z.2) :=
    measurable_from_prod_countable_right (fun n => measurable_clockRestart n t)
  exact h.comp ((measurable_arrivalNumber t).prodMk measurable_id)

theorem arrivalNumber_of_count {t : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (hn : clockCount ξ t = n) : arrivalNumber t ξ = n := by
  rw [arrivalNumber, hn]
  exact ENat.toNat_coe n

theorem clockHistory_of_count {t : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (hn : clockCount ξ t = n) :
    clockHistory t ξ = clockHistoryOf n (clockVector n ξ) := by
  rw [clockHistory, arrivalNumber_of_count hn]

theorem clockRestartAtTime_of_count {t : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (hn : clockCount ξ t = n) : clockRestartAtTime t ξ = clockRestart n t ξ := by
  rw [clockRestartAtTime, arrivalNumber_of_count hn]

theorem exponentialClocks_partition_count (t : ℝ) (E : Set (ℕ → ℝ)) (hE : MeasurableSet E) :
    exponentialClocks E =
      ∑' n : ℕ, exponentialClocks {ξ | clockCount ξ t = n ∧ ξ ∈ E} := by
  let D : ℕ → Set (ℕ → ℝ) := fun n => {ξ | clockCount ξ t = n ∧ ξ ∈ E}
  have hm (n : ℕ) : MeasurableSet (D n) := (measurableSet_clockCount_eq t n).inter hE
  have hd : Pairwise (fun m n => Disjoint (D m) (D n)) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro ξ hm hn
    exact hmn (by exact_mod_cast hm.1.symm.trans hn.1)
  have he : E =ᵐ[exponentialClocks] ⋃ n, D n := by
    apply eventuallyEq_set.mpr
    filter_upwards [exponentialClocks_ae_valid] with ξ hξ
    obtain ⟨n, hn⟩ := clockCount_exists_eq hξ t
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨n, hn, h⟩
    · intro h
      obtain ⟨r, hr⟩ := mem_iUnion.mp h
      exact hr.2
  rw [measure_congr he, measure_iUnion hd hm]

theorem exponentialClocks_history_restart_probability {t : ℝ} (ht : 0 ≤ t)
    (A : Set (ℕ × (ℕ → ℝ))) (hA : MeasurableSet A)
    (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    exponentialClocks {ξ | clockHistory t ξ ∈ A ∧ clockRestartAtTime t ξ ∈ B} =
      exponentialClocks {ξ | clockHistory t ξ ∈ A} * exponentialClocks B := by
  have hHA : MeasurableSet {ξ | clockHistory t ξ ∈ A} :=
    hA.preimage (measurable_clockHistory t)
  have hFB : MeasurableSet {ξ | clockRestartAtTime t ξ ∈ B} :=
    hB.preimage (measurable_clockRestartAtTime t)
  have hn (n : ℕ) :
      exponentialClocks {ξ | clockCount ξ t = n ∧
          (clockHistory t ξ ∈ A ∧ clockRestartAtTime t ξ ∈ B)} =
        exponentialClocks {ξ | clockCount ξ t = n ∧ clockHistory t ξ ∈ A} *
          exponentialClocks B := by
    let An : Set (Fin n → ℝ) := (clockHistoryOf n) ⁻¹' A
    have hAn : MeasurableSet An := hA.preimage (measurable_clockHistoryOf n)
    have he : {ξ | clockCount ξ t = n ∧
        (clockHistory t ξ ∈ A ∧ clockRestartAtTime t ξ ∈ B)} =
        {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ An ∧ clockRestart n t ξ ∈ B} := by
      ext ξ
      by_cases hc : clockCount ξ t = n
      · simp only [mem_setOf_eq, hc, true_and, clockHistory_of_count hc,
          clockRestartAtTime_of_count hc, An, mem_preimage]
      · simp only [mem_setOf_eq, hc, false_and]
    have heA : {ξ | clockCount ξ t = n ∧ clockHistory t ξ ∈ A} =
        {ξ | clockCount ξ t = n ∧ clockVector n ξ ∈ An} := by
      ext ξ
      by_cases hc : clockCount ξ t = n
      · simp only [mem_setOf_eq, hc, true_and, clockHistory_of_count hc, An, mem_preimage]
      · simp only [mem_setOf_eq, hc, false_and]
    rw [he, heA]
    exact exponentialClocks_count_restart_independent ht n An hAn B hB
  calc
    _ = ∑' n : ℕ, exponentialClocks {ξ | clockCount ξ t = n ∧
        (clockHistory t ξ ∈ A ∧ clockRestartAtTime t ξ ∈ B)} :=
      exponentialClocks_partition_count t _ (hHA.inter hFB)
    _ = ∑' n : ℕ, exponentialClocks {ξ | clockCount ξ t = n ∧ clockHistory t ξ ∈ A} *
        exponentialClocks B := tsum_congr hn
    _ = (∑' n : ℕ, exponentialClocks {ξ | clockCount ξ t = n ∧ clockHistory t ξ ∈ A}) *
        exponentialClocks B := ENNReal.tsum_mul_right
    _ = _ := congrArg (fun a => a * exponentialClocks B)
      (exponentialClocks_partition_count t _ hHA).symm

theorem exponentialClocks_restartAtTime_event {t : ℝ} (ht : 0 ≤ t)
    (B : Set (ℕ → ℝ)) (hB : MeasurableSet B) :
    exponentialClocks ((clockRestartAtTime t) ⁻¹' B) = exponentialClocks B := by
  have h := exponentialClocks_history_restart_probability ht univ MeasurableSet.univ B hB
  simpa only [mem_univ, true_and, setOf_true, measure_univ, one_mul] using h

theorem exponentialClocks_restartAtTime_law {t : ℝ} (ht : 0 ≤ t) :
    exponentialClocks.map (clockRestartAtTime t) = exponentialClocks := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (measurable_clockRestartAtTime t) hB]
  exact exponentialClocks_restartAtTime_event ht B hB

theorem clockHistory_indep_restartAtTime {t : ℝ} (ht : 0 ≤ t) :
    IndepFun (clockHistory t) (clockRestartAtTime t) exponentialClocks := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  rw [exponentialClocks_restartAtTime_event ht B hB]
  exact exponentialClocks_history_restart_probability ht A hA B hB

theorem exponentialClocks_history_restart_law {t : ℝ} (ht : 0 ≤ t) :
    exponentialClocks.map (fun ξ => (clockHistory t ξ, clockRestartAtTime t ξ)) =
      (exponentialClocks.map (clockHistory t)).prod exponentialClocks := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_clockHistory t).aemeasurable
    (measurable_clockRestartAtTime t).aemeasurable).mp (clockHistory_indep_restartAtTime ht),
    exponentialClocks_restartAtTime_law ht]

end ProbabilityPowering

import ProbabilityPowering.ClockHistory

set_option autoImplicit false

/-! # Past counts and stationary future increments of the original clock -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

theorem clockPrefix_join_vector_le (ξ : ℕ → ℝ) (n r : ℕ) (hr : r ≤ n) :
    clockPrefix (clockJoin n (clockVector n ξ) (fun _ => 0)) r = clockPrefix ξ r := by
  unfold clockPrefix
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < n := (Finset.mem_range.mp hi).trans_le hr
  simp only [clockJoin, dif_pos hin, clockVector]

theorem clockCount_truncated_history {ξ : ℕ → ℝ} (hξ : ValidClocks ξ)
    {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hn : clockCount ξ t = n) :
    min (clockCount (clockJoin n (clockVector n ξ) (fun _ => 0)) s) (n : WithTop ℕ) =
      clockCount ξ s := by
  let η := clockJoin n (clockVector n ξ) (fun _ => 0)
  have hη : ∀ i, 0 ≤ η i := by
    intro i
    by_cases hi : i < n
    · simpa only [η, clockJoin, dif_pos hi, clockVector] using (hξ.1 i).le
    · simp only [η, clockJoin, dif_neg hi, le_refl]
  have ht : 0 ≤ t := hs.trans hst
  have hnt := (clockCount_eq_iff (fun r => (hξ.1 r).le) ht n).mp hn
  obtain ⟨r, hr⟩ := clockCount_exists_eq hξ s
  have hsr := (clockCount_eq_iff (fun i => (hξ.1 i).le) hs r).mp hr
  have hle : clockCount ξ s ≤ n :=
    (clockCount_le_iff (fun i => (hξ.1 i).le) s n).mpr (hst.trans_lt hnt.2)
  have hrn : r ≤ n := by rw [hr] at hle; exact_mod_cast hle
  rw [hr]
  apply le_antisymm
  · by_cases hrlt : r < n
    · apply (min_le_left _ _).trans
      apply (clockCount_le_iff hη s r).mpr
      rw [clockPrefix_join_vector_le ξ n (r + 1) (by omega)]
      exact hsr.2
    · have hre : r = n := by omega
      subst r
      exact min_le_right _ _
  · apply le_min
    · apply (clockCount_ge_iff hη hs r).mpr
      rw [clockPrefix_join_vector_le ξ n r hrn]
      exact hsr.1
    · exact_mod_cast hrn

def clockHistoryCount (s : ℝ) (h : ℕ × (ℕ → ℝ)) : ℕ :=
  ENat.toNat (min (clockCount h.2 s) (h.1 : WithTop ℕ))

theorem measurable_clockHistoryCount (s : ℝ) : Measurable (clockHistoryCount s) := by
  have hc : @Measurable (ℕ × (ℕ → ℝ)) ℕ∞ _ ENat.instMeasurableSpace
      (fun h => clockCount h.2 s) :=
    (measurable_clockCount s).comp measurable_snd
  exact (measurable_of_countable
    (fun z : ℕ∞ × ℕ => ENat.toNat (min z.1 (z.2 : ℕ∞)))).comp (hc.prodMk measurable_fst)

theorem clockHistoryCount_eq {ξ : ℕ → ℝ} (hξ : ValidClocks ξ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    clockHistoryCount s (clockHistory t ξ) = arrivalNumber s ξ := by
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ t
  rw [clockHistory_of_count hn]
  change ENat.toNat (min (clockCount (clockJoin n (clockVector n ξ) (fun _ => 0)) s)
    (n : WithTop ℕ)) = ENat.toNat (clockCount ξ s)
  rw [clockCount_truncated_history hξ hs hst hn]

def clockIncrement (t u : ℝ) (ξ : ℕ → ℝ) : ℕ :=
  arrivalNumber (t + u) ξ - arrivalNumber t ξ

theorem measurable_clockIncrement (t u : ℝ) : Measurable (clockIncrement t u) :=
  (measurable_arrivalNumber (t + u)).sub (measurable_arrivalNumber t)

theorem clockIncrement_eq_restart {ξ : ℕ → ℝ} (hξ : ValidClocks ξ)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    clockIncrement t u ξ = arrivalNumber u (clockRestartAtTime t ξ) := by
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ t
  obtain ⟨l, hl⟩ := clockCount_exists_eq hξ (t + u)
  have hnt := (clockCount_eq_iff (fun r => (hξ.1 r).le) ht n).mp hn
  have hge : (n : WithTop ℕ) ≤ clockCount ξ (t + u) :=
    (clockCount_ge_iff (fun r => (hξ.1 r).le) (add_nonneg ht hu) n).mpr
      (hnt.1.trans (le_add_of_nonneg_right hu))
  have hnl : n ≤ l := by rw [hl] at hge; exact_mod_cast hge
  have hfuture : clockCount (clockRestart n t ξ) u = ((l - n : ℕ) : WithTop ℕ) := by
    apply (clockRestart_count_iff hξ.1 ht hu hn (l - n)).mpr
    simpa only [← Nat.cast_add, Nat.add_sub_of_le hnl] using hl
  rw [clockIncrement, arrivalNumber_of_count hl, arrivalNumber_of_count hn,
    clockRestartAtTime_of_count hn, arrivalNumber_of_count hfuture]

theorem exponentialClocks_arrivalNumber_probability (t : ℝ≥0) (n : ℕ) :
    exponentialClocks {ξ | arrivalNumber t ξ = n} = poissonPMF t n := by
  have he : {ξ | arrivalNumber t ξ = n} =ᵐ[exponentialClocks]
      {ξ | clockCount ξ t = n} := by
    apply eventuallyEq_set.mpr
    filter_upwards [exponentialClocks_ae_valid] with ξ hξ
    obtain ⟨r, hr⟩ := clockCount_exists_eq hξ t
    rw [arrivalNumber_of_count hr, hr]
    exact_mod_cast (Iff.rfl : r = n ↔ r = n)
  rw [measure_congr he, exponentialClocks_count_mass]

theorem exponentialClocks_arrivalNumber_law (t : ℝ≥0) :
    exponentialClocks.map (arrivalNumber t) = (poissonPMF t).toMeasure := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_arrivalNumber t) (measurableSet_singleton n),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n)]
  exact exponentialClocks_arrivalNumber_probability t n

theorem exponentialClocks_increment_law (t u : ℝ≥0) :
    exponentialClocks.map (clockIncrement t u) = (poissonPMF u).toMeasure := by
  have he : clockIncrement t u =ᵐ[exponentialClocks]
      (arrivalNumber u) ∘ clockRestartAtTime t := by
    filter_upwards [exponentialClocks_ae_valid] with ξ hξ
    exact clockIncrement_eq_restart hξ t.coe_nonneg u.coe_nonneg
  rw [Measure.map_congr he, ← Measure.map_map (measurable_arrivalNumber u)
    (measurable_clockRestartAtTime t), exponentialClocks_restartAtTime_law t.coe_nonneg,
    exponentialClocks_arrivalNumber_law]

theorem pastCounts_indep_clockRestart {ι : Type*} (s : ι → ℝ≥0) (t : ℝ≥0)
    (hst : ∀ i, s i ≤ t) :
    IndepFun (fun ξ i => arrivalNumber (s i) ξ) (clockRestartAtTime t) exponentialClocks := by
  have hf : Measurable (fun h : ℕ × (ℕ → ℝ) => fun i => clockHistoryCount (s i) h) :=
    measurable_pi_lambda _ (fun i => measurable_clockHistoryCount (s i))
  apply ((clockHistory_indep_restartAtTime t.coe_nonneg).comp hf measurable_id).congr
  · filter_upwards [exponentialClocks_ae_valid] with ξ hξ
    funext i
    exact clockHistoryCount_eq hξ (s i).coe_nonneg (hst i)
  · exact Filter.EventuallyEq.rfl

theorem pastCounts_indep_clockIncrement {ι : Type*} (s : ι → ℝ≥0) (t u : ℝ≥0)
    (hst : ∀ i, s i ≤ t) :
    IndepFun (fun ξ i => arrivalNumber (s i) ξ) (clockIncrement t u) exponentialClocks := by
  apply ((pastCounts_indep_clockRestart s t hst).comp measurable_id
    (measurable_arrivalNumber u)).congr
  · exact Filter.EventuallyEq.rfl
  · filter_upwards [exponentialClocks_ae_valid] with ξ hξ
    exact (clockIncrement_eq_restart hξ t.coe_nonneg u.coe_nonneg).symm

end ProbabilityPowering

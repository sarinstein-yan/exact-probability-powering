import ProbabilityPowering.PoissonWords
import ProbabilityPowering.CountGroups

set_option autoImplicit false

/-! # Finite clock prefixes and independent infinite suffixes -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

theorem infinitePi_groups_indep {ι β : Type*} [MeasurableSpace β]
    (μ : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)] (S : Set ι) :
    IndepFun (S.restrict : (ι → β) → S → β)
      (Sᶜ.restrict : (ι → β) → ↥(Sᶜ) → β) (Measure.infinitePi μ) := by
  let m : ι → MeasurableSpace (ι → β) := fun i =>
    MeasurableSpace.comap (fun c => c i) inferInstance
  have hi : iIndep m (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)
  have hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace (ι → β)) :=
    fun i => (measurable_pi_apply i).comap_le
  have hd := indep_iSup_of_disjoint hm hi (S := S) (T := Sᶜ) disjoint_compl_right
  change Indep (MeasurableSpace.comap S.restrict inferInstance)
    (MeasurableSpace.comap Sᶜ.restrict inferInstance) (Measure.infinitePi μ)
  simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, Set.restrict_apply, iSup_subtype, m] using hd

def clockVector (n : ℕ) (ξ : ℕ → ℝ) : Fin n → ℝ := fun i => ξ i
def clockSuffix (n : ℕ) (ξ : ℕ → ℝ) : ℕ → ℝ := fun r => ξ (n + r)

theorem measurable_clockVector (n : ℕ) : Measurable (clockVector n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (i : ℕ))

theorem measurable_clockSuffix (n : ℕ) : Measurable (clockSuffix n) :=
  measurable_pi_lambda _ (fun r => measurable_pi_apply (n + r))

def finiteClockLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => expMeasure 1)

instance (n : ℕ) : IsProbabilityMeasure (finiteClockLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => expMeasure 1)))

theorem exponentialClocks_vector_law (n : ℕ) :
    exponentialClocks.map (clockVector n) = finiteClockLaw n := by
  have hi := exponentialClocks_independent.precomp
    (show Function.Injective (fun i : Fin n => (i : ℕ)) from Fin.val_injective)
  unfold clockVector
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun i : Fin n => measurable_pi_apply (i : ℕ))).mp hi]
  simp only [exponentialClocks_eval, Measure.infinitePi_eq_pi]
  rfl

theorem exponentialClocks_suffix_law (n : ℕ) :
    exponentialClocks.map (clockSuffix n) = exponentialClocks := by
  have hi := exponentialClocks_independent.precomp
    (show Function.Injective (fun r : ℕ => n + r) from fun _ _ h => Nat.add_left_cancel h)
  unfold clockSuffix
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun r : ℕ => measurable_pi_apply (n + r))).mp hi]
  simp only [exponentialClocks_eval]
  rfl

theorem clockVector_indep_suffix (n : ℕ) :
    IndepFun (clockVector n) (clockSuffix n) exponentialClocks := by
  let S : Set ℕ := {r | r < n}
  let f : (S → ℝ) → Fin n → ℝ := fun v i => v ⟨i.val, i.isLt⟩
  let g : (↥(Sᶜ) → ℝ) → ℕ → ℝ := fun v r => v ⟨n + r, by simp [S]⟩
  have hf : Measurable f := measurable_pi_lambda _ (fun i =>
    measurable_pi_apply (⟨i.val, i.isLt⟩ : S))
  have hg : Measurable g := measurable_pi_lambda _ (fun r =>
    measurable_pi_apply (⟨n + r, by simp [S]⟩ : ↥(Sᶜ)))
  exact (infinitePi_groups_indep (fun _ : ℕ => expMeasure 1) S).comp hf hg

theorem exponentialClocks_split_law (n : ℕ) :
    exponentialClocks.map (fun ξ => (clockVector n ξ, clockSuffix n ξ)) =
      (finiteClockLaw n).prod exponentialClocks := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_clockVector n).aemeasurable
    (measurable_clockSuffix n).aemeasurable).mp (clockVector_indep_suffix n),
    exponentialClocks_vector_law, exponentialClocks_suffix_law]

def clockJoin (n : ℕ) (v : Fin n → ℝ) (η : ℕ → ℝ) : ℕ → ℝ :=
  fun r => if hr : r < n then v ⟨r, hr⟩ else η (r - n)

theorem clockJoin_vector_suffix (n : ℕ) (ξ : ℕ → ℝ) :
    clockJoin n (clockVector n ξ) (clockSuffix n ξ) = ξ := by
  funext r
  by_cases hr : r < n
  · simp [clockJoin, clockVector, hr]
  · simp [clockJoin, clockSuffix, hr, Nat.add_sub_of_le (le_of_not_gt hr)]

theorem clockVector_join (n : ℕ) (v : Fin n → ℝ) (η : ℕ → ℝ) :
    clockVector n (clockJoin n v η) = v := by
  funext i
  simp [clockVector, clockJoin, i.isLt]

theorem clockSuffix_join (n : ℕ) (v : Fin n → ℝ) (η : ℕ → ℝ) :
    clockSuffix n (clockJoin n v η) = η := by
  funext r
  simp [clockSuffix, clockJoin]

theorem measurable_clockJoin (n : ℕ) :
    Measurable (fun z : (Fin n → ℝ) × (ℕ → ℝ) => clockJoin n z.1 z.2) := by
  apply measurable_pi_lambda
  intro r
  by_cases hr : r < n
  · simpa only [clockJoin, dif_pos hr] using
      (measurable_pi_apply (⟨r, hr⟩ : Fin n)).comp measurable_fst
  · simpa only [clockJoin, dif_neg hr] using
      (measurable_pi_apply (r - n)).comp measurable_snd

theorem finiteClockLaw_join_law (n : ℕ) :
    ((finiteClockLaw n).prod exponentialClocks).map
      (fun z => clockJoin n z.1 z.2) = exponentialClocks := by
  rw [← exponentialClocks_split_law n,
    Measure.map_map (measurable_clockJoin n)
      ((measurable_clockVector n).prodMk (measurable_clockSuffix n))]
  have he : (fun z : (Fin n → ℝ) × (ℕ → ℝ) => clockJoin n z.1 z.2) ∘
      (fun ξ => (clockVector n ξ, clockSuffix n ξ)) = id :=
    funext (clockJoin_vector_suffix n)
  rw [he, Measure.map_id]

theorem clockPrefix_eq_vector_sum (n : ℕ) (ξ : ℕ → ℝ) :
    clockPrefix ξ n = ∑ i : Fin n, clockVector n ξ i := by
  simp [clockPrefix, clockVector, Fin.sum_univ_eq_sum_range]

theorem clockPrefix_join (n : ℕ) (v : Fin n → ℝ) (η : ℕ → ℝ) :
    clockPrefix (clockJoin n v η) n = ∑ i, v i := by
  rw [clockPrefix_eq_vector_sum, clockVector_join]

def clockCons (x : ℝ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | r + 1 => η r

theorem measurable_clockCons :
    Measurable (fun z : ℝ × (ℕ → ℝ) => clockCons z.1 z.2) := by
  apply measurable_pi_lambda
  intro r
  cases r with
  | zero => exact measurable_fst
  | succ r => exact (measurable_pi_apply r).comp measurable_snd

theorem clockCons_head_suffix (ξ : ℕ → ℝ) :
    clockCons (ξ 0) (clockSuffix 1 ξ) = ξ := by
  funext r
  cases r with
  | zero => rfl
  | succ r => simp [clockCons, clockSuffix, Nat.add_comm]

theorem clockSuffix_clockCons (x : ℝ) (η : ℕ → ℝ) :
    clockSuffix 1 (clockCons x η) = η := by
  funext r
  simp [clockSuffix, Nat.add_comm, clockCons]

theorem clockHead_indep_suffix :
    IndepFun (fun ξ : ℕ → ℝ => ξ 0) (clockSuffix 1) exponentialClocks := by
  exact (clockVector_indep_suffix 1).comp (measurable_pi_apply (0 : Fin 1)) measurable_id

theorem exponentialClocks_head_suffix_law :
    exponentialClocks.map (fun ξ : ℕ → ℝ => (ξ 0, clockSuffix 1 ξ)) =
      (expMeasure 1).prod exponentialClocks := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_clockSuffix 1).aemeasurable).mp clockHead_indep_suffix,
    exponentialClocks_eval, exponentialClocks_suffix_law]

theorem unitExp_clockCons_law :
    ((expMeasure 1).prod exponentialClocks).map
      (fun z : ℝ × (ℕ → ℝ) => clockCons z.1 z.2) = exponentialClocks := by
  rw [← exponentialClocks_head_suffix_law,
    Measure.map_map measurable_clockCons
      ((measurable_pi_apply 0).prodMk (measurable_clockSuffix 1))]
  have he : (fun z : ℝ × (ℕ → ℝ) => clockCons z.1 z.2) ∘
      (fun ξ : ℕ → ℝ => (ξ 0, clockSuffix 1 ξ)) = id :=
    funext clockCons_head_suffix
  rw [he, Measure.map_id]

theorem exponentialClocks_lintegral_join (n : ℕ) (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ, f ξ ∂exponentialClocks) =
      ∫⁻ v, ∫⁻ η, f (clockJoin n v η) ∂exponentialClocks ∂finiteClockLaw n := by
  calc
    _ = ∫⁻ ξ, f ξ ∂((finiteClockLaw n).prod exponentialClocks).map
        (fun z => clockJoin n z.1 z.2) := by rw [finiteClockLaw_join_law]
    _ = ∫⁻ z, f (clockJoin n z.1 z.2) ∂(finiteClockLaw n).prod exponentialClocks :=
      lintegral_map hf (measurable_clockJoin n)
    _ = _ := lintegral_prod (μ := finiteClockLaw n) (ν := exponentialClocks)
      _ (hf.comp (measurable_clockJoin n)).aemeasurable

theorem exponentialClocks_lintegral_cons (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ξ, f ξ ∂exponentialClocks) =
      ∫⁻ x, ∫⁻ η, f (clockCons x η) ∂exponentialClocks ∂expMeasure 1 := by
  calc
    _ = ∫⁻ ξ, f ξ ∂((expMeasure 1).prod exponentialClocks).map
        (fun z => clockCons z.1 z.2) := by rw [unitExp_clockCons_law]
    _ = ∫⁻ z, f (clockCons z.1 z.2) ∂(expMeasure 1).prod exponentialClocks :=
      lintegral_map hf measurable_clockCons
    _ = _ := lintegral_prod (μ := expMeasure 1) (ν := exponentialClocks)
      _ (hf.comp measurable_clockCons).aemeasurable

end ProbabilityPowering

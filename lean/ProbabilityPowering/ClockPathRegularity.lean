import ProbabilityPowering.ClockLabelProcesses

set_option autoImplicit false

/-! # Monotone right-continuous count paths and joint time measurability -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

theorem clockCount_right_stable {ξ : ℕ → ℝ} (hξ : ValidClocks ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, t ≤ s → s < t + δ → clockCount ξ s = clockCount ξ t := by
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ t
  have hw := (clockCount_eq_iff (fun i => (hξ.1 i).le) ht n).mp hn
  refine ⟨clockPrefix ξ (n + 1) - t, sub_pos.mpr hw.2, ?_⟩
  intro s hst hs
  rw [hn]
  apply (clockCount_eq_iff (fun i => (hξ.1 i).le) (ht.trans hst) n).mpr
  exact ⟨hw.1.trans hst, by linarith⟩

theorem clockWord_right_stable {α : Type*} {z : (ℕ → α) × (ℕ → ℝ)}
    (hξ : ValidClocks z.2) {t : ℝ} (ht : 0 ≤ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, t ≤ s → s < t + δ → clockWord s z = clockWord t z := by
  obtain ⟨δ, hδ, h⟩ := clockCount_right_stable hξ ht
  refine ⟨δ, hδ, fun s hst hs => ?_⟩
  simp only [clockWord, h s hst hs]

theorem clockLabelCounts_right_stable {α : Type*} [DecidableEq α]
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) {t : ℝ} (ht : 0 ≤ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, t ≤ s → s < t + δ →
      clockLabelCounts s z = clockLabelCounts t z := by
  obtain ⟨δ, hδ, h⟩ := clockWord_right_stable (z := z) hξ ht
  exact ⟨δ, hδ, fun s hst hs => congrArg wordCounts (h s hst hs)⟩

theorem clockLabelCounts_monotone {α : Type*} [DecidableEq α]
    {z : (ℕ → α) × (ℕ → ℝ)} (hξ : ValidClocks z.2) (a : α) :
    Monotone (fun t : ℝ≥0 => clockLabelCounts t z a) := by
  intro s t hst
  exact samples_count_mono z.1 a (arrivalNumber_monotone hξ hst)

theorem measurableSet_joint_clockCount_le (n : ℕ) :
    MeasurableSet {z : ℝ × (ℕ → ℝ) | clockCount z.2 z.1 ≤ n} := by
  have he : {z : ℝ × (ℕ → ℝ) | clockCount z.2 z.1 ≤ n} =
      ⋃ r : ℕ, ⋃ _ : r ≤ n, {z | z.1 < clockPrefix z.2 (r + 1)} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, clockCount_le_iff_exists, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion (fun r => MeasurableSet.iUnion (fun _ =>
    measurableSet_lt measurable_fst ((measurable_clockPrefix (r + 1)).comp measurable_snd)))

theorem measurable_joint_clockCount :
    @Measurable (ℝ × (ℕ → ℝ)) ℕ∞ _ ENat.instMeasurableSpace (fun z => clockCount z.2 z.1) := by
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {z : ℝ × (ℕ → ℝ) | clockCount z.2 z.1 = (n : WithTop ℕ)}
  cases n with
  | zero =>
    have he : {z : ℝ × (ℕ → ℝ) | clockCount z.2 z.1 = (0 : ℕ)} =
        {z | clockCount z.2 z.1 ≤ (0 : ℕ)} := by
      ext z
      exact ⟨fun h => le_of_eq h, fun h => le_antisymm h bot_le⟩
    rw [he]
    exact measurableSet_joint_clockCount_le 0
  | succ n =>
    have he : {z : ℝ × (ℕ → ℝ) | clockCount z.2 z.1 = ((n + 1 : ℕ) : WithTop ℕ)} =
        {z | clockCount z.2 z.1 ≤ ((n + 1 : ℕ) : WithTop ℕ)} \
          {z | clockCount z.2 z.1 ≤ (n : WithTop ℕ)} := by
      ext z
      exact Set.ext_iff.mp (clockCount_succ_event z.1 n) z.2
    rw [he]
    exact (measurableSet_joint_clockCount_le (n + 1)).diff (measurableSet_joint_clockCount_le n)

theorem measurable_joint_arrivalNumber :
    Measurable (fun z : ℝ × (ℕ → ℝ) => arrivalNumber z.1 z.2) :=
  (measurable_of_countable ENat.toNat).comp measurable_joint_clockCount

variable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

local instance clockPathRegularityListMeasurable : MeasurableSpace (List α) := ⊤

theorem measurable_joint_clockWord :
    Measurable (fun z : ℝ × ((ℕ → α) × (ℕ → ℝ)) => clockWord z.1 z.2) := by
  have hs : Measurable (fun z : (ℕ → α) × ℕ => samples z.1 z.2) :=
    measurable_from_prod_countable_left (fun n => measurable_samples_top n)
  exact hs.comp (((measurable_fst.comp measurable_snd)).prodMk
    (measurable_joint_arrivalNumber.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

variable [DecidableEq α]

theorem measurable_joint_clockLabelCounts :
    Measurable (fun z : ℝ × ((ℕ → α) × (ℕ → ℝ)) => clockLabelCounts z.1 z.2) :=
  (measurable_of_countable wordCounts).comp measurable_joint_clockWord

theorem clockedOracle_labelProcess_marginal (p : PMF α) (a : α) (t : ℝ≥0) :
    (clockedOracleLaw p).map (fun z => clockLabelProcess a z t) =
      poissonMeasure (sourceRates p a * t) := by
  have h := congrArg (fun μ : Measure (α → ℕ) => μ.map (fun c => c a))
    (clockedOracle_labelCounts_poisson p t)
  dsimp only at h
  rw [Measure.map_map (measurable_pi_apply a) (measurable_clockLabelCounts t),
    poissonCountsLaw, Measure.infinitePi_map_eval] at h
  exact h

omit [Countable α] in
theorem clockedOracle_ae_zero_mass_paths (p : PMF α) :
    ∀ᵐ z ∂clockedOracleLaw p, ∀ a, p a = 0 → ∀ t : ℝ, clockLabelCounts t z a = 0 := by
  have hω : ∀ᵐ z ∂clockedOracleLaw p, ∀ n, z.1 n ∈ p.support :=
    (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      (iidStream_ae_mem_support p)
  filter_upwards [hω] with z hz
  intro a ha t
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨r, he⟩ := List.mem_ofFn.mp hmem
  have hpos := hz r
  have he' : z.1 r = a := he
  rw [he'] at hpos
  exact hpos ha

end ProbabilityPowering

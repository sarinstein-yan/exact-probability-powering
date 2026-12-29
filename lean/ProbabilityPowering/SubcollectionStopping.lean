import ProbabilityPowering.CollisionExpectation
import ProbabilityPowering.CountGroups

set_option autoImplicit false

/-!
# First collisions in an arbitrary subcollection of the original labels

All original draws and original clock intervals are retained. Labels outside
the selected set do not advance any selected count; the selected rates are
not renormalized. Empty and zero-mass subcollections keep an infinite time.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*}

theorem clockedTime_survives_iff (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α)
    {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} (hN : clockCount ξ t = n) :
    ENNReal.ofReal t < clockedTime τ (ω, ξ) ↔ (n : WithTop ℕ) < τ ω := by
  cases hτ : τ ω with
  | coe m =>
    rw [clockedTime_of_eq_prefix τ (ω, ξ) m hτ (fun r => (hξ.1 r).le),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, clockCount_prefix_comparison hξ ht hN]
    change n < m ↔ (n : ENat) < (m : ENat)
    simp
  | top =>
    have hpos : ENNReal.ofReal t < clockedTime τ (ω, ξ) := by
      obtain ⟨m, hm⟩ := hξ.exists_after t
      apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hm)
      rw [clockedTime]
      have hr (r : ℕ) : requestIndicator τ r ω = 1 := by simp [requestIndicator, hτ]
      simp only [hr, one_mul]
      rw [clockPrefix, ENNReal.ofReal_sum_of_nonneg (fun r _ => (hξ.1 r).le)]
      exact ENNReal.sum_le_tsum (Finset.range (m + 1))
    simpa using hpos

theorem clockedTime_top_of_valid (τ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α)
    {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) (hτ : τ ω = ⊤) :
    clockedTime τ (ω, ξ) = ⊤ := by
  by_contra hfin
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ (clockedTime τ (ω, ξ)).toReal
  have hlt := (clockedTime_survives_iff τ ω hξ ENNReal.toReal_nonneg hn).mpr
    (show (n : WithTop ℕ) < τ ω by rw [hτ]; exact WithTop.coe_lt_top n)
  rw [ENNReal.ofReal_toReal hfin] at hlt
  exact lt_irrefl _ hlt

variable [DecidableEq α]

def subcollectionCollisionTime (k : ℕ) (S : Set α) (ω : ℕ → α) : WithTop ℕ :=
  if h : ∃ n a, a ∈ S ∧ k ≤ (samples ω n).count a then (Nat.find h : WithTop ℕ) else ⊤

theorem subcollectionCollisionTime_le_iff (ω : ℕ → α) (k n : ℕ) (S : Set α) :
    subcollectionCollisionTime k S ω ≤ n ↔ ∃ a ∈ S, k ≤ (samples ω n).count a := by
  unfold subcollectionCollisionTime
  split_ifs with h
  · norm_cast
    constructor
    · intro hn
      obtain ⟨a, ha, hc⟩ := Nat.find_spec h
      exact ⟨a, ha, hc.trans (samples_count_mono ω a hn)⟩
    · exact fun hn => Nat.find_min' h hn
  · have hn : ¬ ∃ a ∈ S, k ≤ (samples ω n).count a := fun hn => h ⟨n, hn⟩
    simp [hn]

theorem subcollectionCollisionTime_ne_top_iff (ω : ℕ → α) (k : ℕ) (S : Set α) :
    subcollectionCollisionTime k S ω ≠ ⊤ ↔ ∃ n a, a ∈ S ∧ k ≤ (samples ω n).count a := by
  unfold subcollectionCollisionTime
  split_ifs with h <;> simp [h]

theorem subcollectionCollisionTime_empty (ω : ℕ → α) (k : ℕ) :
    subcollectionCollisionTime k ∅ ω = ⊤ := by
  simp [subcollectionCollisionTime]

theorem subcollectionCollisionTime_univ (ω : ℕ → α) (k : ℕ) :
    subcollectionCollisionTime k univ ω = collisionTime k ω := by
  simp [subcollectionCollisionTime, collisionTime]

theorem subcollectionCollisionTime_antitone (ω : ℕ → α) (k : ℕ)
    {S R : Set α} (hSR : S ⊆ R) :
    subcollectionCollisionTime k R ω ≤ subcollectionCollisionTime k S ω := by
  cases ht : subcollectionCollisionTime k S ω with
  | top => exact le_top
  | coe n =>
    obtain ⟨a, ha, hc⟩ := (subcollectionCollisionTime_le_iff ω k n S).mp (le_of_eq ht)
    exact (subcollectionCollisionTime_le_iff ω k n R).mpr ⟨a, hSR ha, hc⟩

def clockedSubcollectionTime (k : ℕ) (S : Set α) : ((ℕ → α) × (ℕ → ℝ)) → ℝ≥0∞ :=
  clockedTime (subcollectionCollisionTime k S)

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem subcollectionCollisionTime_isStoppingTime (k : ℕ) (S : Set α) :
    IsStoppingTime (sampleFiltration (α := α)) (subcollectionCollisionTime k S) := by
  intro n
  have he : {ω : ℕ → α | subcollectionCollisionTime k S ω ≤ n} =
      (fun ω => samples ω n) ⁻¹' {w | ∃ a ∈ S, k ≤ w.count a} := by
    ext ω
    exact subcollectionCollisionTime_le_iff ω k n S
  change MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → α => samples ω n) ⊤]
    {ω | subcollectionCollisionTime k S ω ≤ n}
  rw [he]
  exact ⟨{w : List α | ∃ a ∈ S, k ≤ w.count a}, trivial, rfl⟩

theorem measurable_clockedSubcollectionTime (k : ℕ) (S : Set α) :
    Measurable (clockedSubcollectionTime k S) :=
  measurable_clockedTime (subcollectionCollisionTime_isStoppingTime k S)

theorem clockedSubcollectionTime_mean (p : PMF α) (k : ℕ) (S : Set α) :
    (∫⁻ z, clockedSubcollectionTime k S z ∂clockedOracleLaw p) =
      ∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p :=
  clockedTime_mean p (subcollectionCollisionTime_isStoppingTime k S)

omit [Countable α] in
theorem iidStream_ae_subcollectionCollisionTime_finite (p : PMF α) (k : ℕ) (S : Set α)
    (hS : ∃ a ∈ S, p a ≠ 0) :
    ∀ᵐ ω ∂iidStream p, subcollectionCollisionTime k S ω ≠ ⊤ := by
  obtain ⟨a, ha, hp⟩ := hS
  filter_upwards [iidStream_ae_frequently p a hp] with ω hω
  obtain ⟨n, hn⟩ := exists_count_ge_of_frequently ω a hω k
  exact (subcollectionCollisionTime_ne_top_iff ω k S).mpr ⟨n, a, ha, hn⟩

omit [Countable α] in
theorem clockedSubcollectionTime_ae_finite (p : PMF α) (k : ℕ) (S : Set α)
    (hS : ∃ a ∈ S, p a ≠ 0) :
    ∀ᵐ z ∂clockedOracleLaw p, clockedSubcollectionTime k S z ≠ ⊤ := by
  have hl : ∀ᵐ z ∂clockedOracleLaw p, subcollectionCollisionTime k S z.1 ≠ ⊤ :=
    (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      (iidStream_ae_subcollectionCollisionTime_finite p k S hS)
  filter_upwards [hl] with z hz
  cases ht : subcollectionCollisionTime k S z.1 with
  | top => exact False.elim (hz ht)
  | coe n => exact clockedTime_ne_top_of_eq _ z n ht

omit [Countable α] in
theorem iidStream_ae_subcollectionCollisionTime_top (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (hS : ∀ a ∈ S, p a = 0) :
    ∀ᵐ ω ∂iidStream p, subcollectionCollisionTime k S ω = ⊤ := by
  filter_upwards [iidStream_ae_mem_support p] with ω hω
  apply not_not.mp
  intro hn
  obtain ⟨n, a, ha, hc⟩ := (subcollectionCollisionTime_ne_top_iff ω k S).mp hn
  have hmem : a ∈ samples ω n := List.count_pos_iff.mp (lt_of_lt_of_le hk hc)
  obtain ⟨r, he⟩ := List.mem_ofFn.mp hmem
  have hp := hω r
  have he' : ω r = a := he
  rw [he'] at hp
  change p a ≠ 0 at hp
  exact hp (hS a ha)

omit [Countable α] in
theorem clockedSubcollectionTime_ae_top (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (hS : ∀ a ∈ S, p a = 0) :
    ∀ᵐ z ∂clockedOracleLaw p, clockedSubcollectionTime k S z = ⊤ := by
  have hl : ∀ᵐ z ∂clockedOracleLaw p, subcollectionCollisionTime k S z.1 = ⊤ :=
    (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      (iidStream_ae_subcollectionCollisionTime_top p hk S hS)
  have hc : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  filter_upwards [hl, hc] with z hz hξ
  exact clockedTime_top_of_valid _ z.1 hξ hz

omit [Countable α] [MeasurableSingletonClass α] in
theorem clockedSubcollectionTime_ae_survives_iff (p : PMF α) (k : ℕ) (S : Set α)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z ∂clockedOracleLaw p, ENNReal.ofReal t < clockedSubcollectionTime k S z ↔
      ∀ a : S, clockLabelCounts t z a < k := by
  have hc : ∀ᵐ z ∂clockedOracleLaw p, ValidClocks z.2 :=
    (measurePreserving_snd (μ := iidStream p) (ν := exponentialClocks)).quasiMeasurePreserving.ae
      exponentialClocks_ae_valid
  filter_upwards [hc] with z hξ
  obtain ⟨n, hn⟩ := clockCount_exists_eq hξ t
  simp_rw [clockLabelCounts_of_count t z n hn]
  rw [clockedSubcollectionTime, clockedTime_survives_iff _ z.1 hξ ht hn, lt_iff_not_ge,
    subcollectionCollisionTime_le_iff]
  simp only [not_exists, not_and, not_le, Subtype.forall]

theorem clockedOracle_subcollection_counts_law (p : PMF α) (t : ℝ≥0) (S : Set α) :
    (clockedOracleLaw p).map (fun z => S.restrict (clockLabelCounts t z)) =
      poissonCountsLaw (fun a : S => sourceRates p a) t := by
  change (clockedOracleLaw p).map (S.restrict ∘ clockLabelCounts t) = _
  rw [← Measure.map_map (measurable_restrict S) (measurable_clockLabelCounts t),
    clockedOracle_labelCounts_poisson, poissonCounts_restrict_law]

theorem clockedSubcollectionTime_survival_poissonCounts (p : PMF α) (k : ℕ) (S : Set α) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedSubcollectionTime k S z} =
      poissonCountsLaw (fun a : S => sourceRates p a) t (poissonNoCollision k) := by
  have hm : Measurable (fun z : (ℕ → α) × (ℕ → ℝ) => S.restrict (clockLabelCounts t z)) :=
    (measurable_restrict S).comp (measurable_clockLabelCounts (α := α) t)
  calc
    _ = clockedOracleLaw p ((fun z => S.restrict (clockLabelCounts t z)) ⁻¹' poissonNoCollision k) := by
      apply measure_congr
      exact eventuallyEq_set.mpr (clockedSubcollectionTime_ae_survives_iff p k S t.coe_nonneg)
    _ = _ := by
      rw [← Measure.map_apply hm (measurableSet_poissonNoCollision k),
        clockedOracle_subcollection_counts_law]

theorem clockedSubcollectionTime_survival_product (p : PMF α) (k : ℕ) (S : Set α) (t : ℝ≥0) :
    clockedOracleLaw p {z | ENNReal.ofReal t < clockedSubcollectionTime k S z} =
      ∏' a : S, ENNReal.ofReal (collisionPhi k (mass p a * t)) := by
  rw [clockedSubcollectionTime_survival_poissonCounts, poissonCounts_noCollision_product]
  rfl

end ProbabilityPowering

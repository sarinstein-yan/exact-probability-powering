import ProbabilityPowering.SubcollectionStopping

set_option autoImplicit false

/-! # Collision-scale bounds for the actual subcollection stopping time -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*}

def subcollectionCollisionScale (p : PMF α) (k : ℕ) (S : Set α) : ℝ :=
  (∑' a : S, mass p a ^ k) ^ (1 / (k : ℝ))

theorem subcollectionCollisionScale_nonneg (p : PMF α) (k : ℕ) (S : Set α) :
    0 ≤ subcollectionCollisionScale p k S :=
  Real.rpow_nonneg (tsum_nonneg (fun a : S => pow_nonneg (mass_nonneg p a) k)) _

theorem subcollectionCollisionScale_pow (p : PMF α) {k : ℕ} (hk : 0 < k) (S : Set α) :
    subcollectionCollisionScale p k S ^ k = ∑' a : S, mass p a ^ k := by
  simpa only [subcollectionCollisionScale, one_div] using
    Real.rpow_inv_natCast_pow (tsum_nonneg (fun a : S => pow_nonneg (mass_nonneg p a) k)) hk.ne'

theorem hasSum_subcollectionRates_power (p : PMF α) {k : ℕ} (hk : 0 < k) (S : Set α) :
    HasSum (fun a : S => (sourceRates p a : ℝ) ^ k) (subcollectionCollisionScale p k S ^ k) := by
  rw [subcollectionCollisionScale_pow p hk]
  exact ((hasSum_mass_power p hk).summable.subtype S).hasSum

theorem subcollectionCollisionScale_pos_iff (p : PMF α) {k : ℕ} (hk : 0 < k) (S : Set α) :
    0 < subcollectionCollisionScale p k S ↔ ∃ a ∈ S, p a ≠ 0 := by
  constructor
  · intro ha
    by_contra h
    push_neg at h
    have he : subcollectionCollisionScale p k S ^ k = 0 := by
      rw [subcollectionCollisionScale_pow p hk]
      have hz (a : S) : mass p a = 0 := by simp [mass, h a a.property]
      simp only [hz, zero_pow hk.ne', tsum_zero]
    exact (pow_ne_zero k ha.ne') he
  · rintro ⟨a, ha, hp⟩
    apply Real.rpow_pos_of_pos
    have hs := (hasSum_mass_power p hk).summable.subtype S
    have hm : 0 < mass p a := ENNReal.toReal_pos hp (p.apply_ne_top a)
    exact lt_of_lt_of_le (pow_pos hm k)
      (hs.le_tsum ⟨a, ha⟩ (fun b _ => pow_nonneg (mass_nonneg p b) k))

theorem subcollectionCollisionScale_eq_zero_iff (p : PMF α) {k : ℕ} (hk : 0 < k) (S : Set α) :
    subcollectionCollisionScale p k S = 0 ↔ ∀ a ∈ S, p a = 0 := by
  have hz : subcollectionCollisionScale p k S = 0 ↔ ¬ 0 < subcollectionCollisionScale p k S := by
    have hn := subcollectionCollisionScale_nonneg p k S
    constructor <;> intro h <;> linarith
  rw [hz, subcollectionCollisionScale_pos_iff p hk]
  simp only [not_exists, not_and, not_not]

variable [DecidableEq α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem clockedSubcollectionTime_survival_bounds (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-((subcollectionCollisionScale p k S * t) ^ k / (k.factorial : ℝ)))) ≤
        clockedOracleLaw p {z | ENNReal.ofReal t < clockedSubcollectionTime k S z} ∧
      clockedOracleLaw p {z | ENNReal.ofReal t < clockedSubcollectionTime k S z} ≤
        ENNReal.ofReal (collisionPhi k (subcollectionCollisionScale p k S * t)) := by
  rw [clockedSubcollectionTime_survival_poissonCounts]
  exact poissonCounts_noCollision_bounds (fun a : S => sourceRates p a) t hk ha
    (hasSum_subcollectionRates_power p hk S)

theorem subcollectionCollisionTime_mean_eq_poisson_integral (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    (∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p) =
      ∫⁻ t : ℝ in Ioi 0,
        poissonCountsLaw (fun a : S => sourceRates p a) t.toNNReal (poissonNoCollision k) := by
  have hS := (subcollectionCollisionScale_pos_iff p hk S).mp ha
  have hfin := clockedSubcollectionTime_ae_finite p k S hS
  calc
    _ = ∫⁻ z, clockedSubcollectionTime k S z ∂clockedOracleLaw p :=
      (clockedSubcollectionTime_mean p k S).symm
    _ = ∫⁻ z, ENNReal.ofReal (clockedSubcollectionTime k S z).toReal ∂clockedOracleLaw p := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with z hz
      exact (ENNReal.ofReal_toReal hz).symm
    _ = ∫⁻ t : ℝ in Ioi 0, clockedOracleLaw p {z | t < (clockedSubcollectionTime k S z).toReal} :=
      lintegral_eq_lintegral_meas_lt (clockedOracleLaw p)
        (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
        (measurable_clockedSubcollectionTime k S).ennreal_toReal.aemeasurable
    _ = ∫⁻ t : ℝ in Ioi 0,
        clockedOracleLaw p {z | ENNReal.ofReal t < clockedSubcollectionTime k S z} := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      apply measure_congr
      apply eventuallyEq_set.mpr
      filter_upwards [hfin] with z hz
      exact (ENNReal.ofReal_lt_iff_lt_toReal ht'.le hz).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      simpa only [Real.coe_toNNReal t ht'.le] using
        clockedSubcollectionTime_survival_poissonCounts p k S t.toNNReal

theorem subcollectionCollisionTime_mean_bounds (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) /
      subcollectionCollisionScale p k S) ≤
        (∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p) ∧
      (∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p) ≤
        ENNReal.ofReal ((k : ℝ) / subcollectionCollisionScale p k S) := by
  rw [subcollectionCollisionTime_mean_eq_poisson_integral p hk S ha]
  exact poissonCounts_survival_integral_bounds (fun a : S => sourceRates p a) hk ha
    (hasSum_subcollectionRates_power p hk S)

theorem clockedSubcollectionTime_mean_bounds (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    ENNReal.ofReal ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) /
      subcollectionCollisionScale p k S) ≤
        (∫⁻ z, clockedSubcollectionTime k S z ∂clockedOracleLaw p) ∧
      (∫⁻ z, clockedSubcollectionTime k S z ∂clockedOracleLaw p) ≤
        ENNReal.ofReal ((k : ℝ) / subcollectionCollisionScale p k S) := by
  rw [clockedSubcollectionTime_mean]
  exact subcollectionCollisionTime_mean_bounds p hk S ha

theorem subcollectionCollisionTime_mean_ne_top (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    (∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (subcollectionCollisionTime_mean_bounds p hk S ha).2

theorem subcollectionCollisionTime_real_integrable (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    Integrable (fun ω => (ENat.toENNReal (subcollectionCollisionTime k S ω)).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal (subcollectionCollisionTime_isStoppingTime k S)).aemeasurable
      (subcollectionCollisionTime_mean_ne_top p hk S ha)

theorem clockedSubcollectionTime_real_integrable (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    Integrable (fun z => (clockedSubcollectionTime k S z).toReal) (clockedOracleLaw p) := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_clockedSubcollectionTime k S).aemeasurable
  rw [clockedSubcollectionTime_mean]
  exact subcollectionCollisionTime_mean_ne_top p hk S ha

def meanSubcollectionCollisionTime (p : PMF α) (k : ℕ) (S : Set α) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p).toReal

theorem meanSubcollectionCollisionTime_eq_integral (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    meanSubcollectionCollisionTime p k S =
      ∫ ω, (ENat.toENNReal (subcollectionCollisionTime k S ω)).toReal ∂iidStream p := by
  symm
  apply integral_toReal
  · exact (measurable_stoppingTimeENNReal (subcollectionCollisionTime_isStoppingTime k S)).aemeasurable
  · filter_upwards [iidStream_ae_subcollectionCollisionTime_finite p k S
      ((subcollectionCollisionScale_pos_iff p hk S).mp ha)] with ω hω
    cases ht : subcollectionCollisionTime k S ω with
    | top => exact False.elim (hω ht)
    | coe n => change (n : ℝ≥0∞) < ⊤; simp

theorem meanSubcollectionCollisionTime_bounds (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : 0 < subcollectionCollisionScale p k S) :
    (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) /
      subcollectionCollisionScale p k S ≤ meanSubcollectionCollisionTime p k S ∧
      meanSubcollectionCollisionTime p k S ≤ (k : ℝ) / subcollectionCollisionScale p k S := by
  obtain ⟨hl, hu⟩ := subcollectionCollisionTime_mean_bounds p hk S ha
  constructor
  · exact (ENNReal.ofReal_le_iff_le_toReal (subcollectionCollisionTime_mean_ne_top p hk S ha)).mp hl
  · exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (Nat.cast_nonneg k) ha.le) hu

omit [Countable α] in
theorem subcollectionCollisionTime_mean_eq_top_of_scale_zero (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Set α) (ha : subcollectionCollisionScale p k S = 0) :
    (∫⁻ ω, ENat.toENNReal (subcollectionCollisionTime k S ω) ∂iidStream p) = ⊤ := by
  have hS := (subcollectionCollisionScale_eq_zero_iff p hk S).mp ha
  calc
    _ = ∫⁻ _ω : ℕ → α, (⊤ : ℝ≥0∞) ∂iidStream p := by
      apply lintegral_congr_ae
      filter_upwards [iidStream_ae_subcollectionCollisionTime_top p hk S hS] with ω hω
      simp [hω]
    _ = _ := by simp

end ProbabilityPowering

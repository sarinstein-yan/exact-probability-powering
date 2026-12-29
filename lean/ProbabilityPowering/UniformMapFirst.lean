import ProbabilityPowering.UniformMapCountBasics

set_option autoImplicit false

/-! # The probability of stopping after one square map vanishes -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

variable {α : Type*} [DecidableEq α]

theorem square_cftpTime_le_one_iff (σ : ℕ → CollisionBlock α 2) :
    cftpTime σ ≤ (1 : ℕ) ↔ (σ 0).word.length = 2 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cftpTime_le_succ_iff]
  change (σ 0).toCollisionMap.exempt = ∅ ↔ _
  rw [← Finset.card_eq_zero, CollisionBlock.square_exempt_card]
  have h := (σ 0).k_le_length
  omega

theorem square_collisionTime_le_two_iff (ω : ℕ → α) :
    collisionTime 2 ω ≤ (2 : ℕ) ↔ ω 0 = ω 1 := by
  rw [collisionTime_le_iff]
  have hs : samples ω 2 = [ω 0, ω 1] := by simp [samples, List.ofFn_succ]
  rw [hs]
  constructor
  · rintro ⟨a, ha⟩
    by_cases h₀ : ω 0 = a <;> by_cases h₁ : ω 1 = a
    · exact h₀.trans h₁.symm
    all_goals simp [h₀, h₁, eq_comm] at ha
  · intro h
    exact ⟨ω 1, by simp [h]⟩

theorem uniformMapCDF_one_eq_pair (n : ℕ) :
    uniformMapCDF n 1 = (iidStream (uniformSource n)).real {ω | ω 0 = ω 1} := by
  unfold uniformMapCDF
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [iidStream_ae_collisionBlock (uniformSource n) (by decide : 0 < 2)] with ω hω
  have ht := collisionTime_eq_block_length (readCollisionBlock 2 (by decide) ω) ω
    (readCollisionBlock_mem_prefix (by decide) ω hω)
  apply propext
  change (uniformMapCount n ω ≤ (1 : ℕ)) ↔ ω 0 = ω 1
  rw [uniformMapCount, square_cftpTime_le_one_iff, ← square_collisionTime_le_two_iff, ht]
  change (readCollisionBlock 2 (by decide) ω).word.length = 2 ↔
    ((readCollisionBlock 2 (by decide) ω).word.length : WithTop ℕ) ≤ (2 : ℕ)
  have h := (readCollisionBlock 2 (by decide) ω).k_le_length
  constructor
  · intro he
    exact WithTop.coe_le_coe.mpr he.le
  · intro he
    have he' : (readCollisionBlock 2 (by decide) ω).word.length ≤ 2 := WithTop.coe_le_coe.mp he
    omega

theorem uniformMapCDF_one (n : ℕ) : uniformMapCDF n 1 = ((n : ℝ) + 1)⁻¹ := by
  rw [uniformMapCDF_one_eq_pair]
  have he : iidStream (uniformSource n) {ω | ω 0 = ω 1} =
      ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
    let E : Set (Fin (n + 1) × Fin (n + 1)) := {xy | xy.1 = xy.2}
    have hE : MeasurableSet E := (Set.to_countable E).measurableSet
    change iidStream (uniformSource n) ((fun ω => (ω 0, ω 1)) ⁻¹' E) = _
    rw [← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hE,
      iidStream_pair_law, Measure.prod_apply hE]
    have hi : ∀ x : Fin (n + 1),
        (uniformSource n).toMeasure (Prod.mk x ⁻¹' E) = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
      intro x
      have hx : Prod.mk x ⁻¹' E = {x} := by ext y; simp [E, eq_comm]
      rw [hx, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), uniformSource_apply_ofReal]
    simp_rw [hi]
    simp
  change (iidStream (uniformSource n) {ω | ω 0 = ω 1}).toReal = _
  rw [he, ENNReal.toReal_ofReal (by positivity)]

theorem tendsto_uniformMapCDF_one :
    Tendsto (fun n => uniformMapCDF n 1) atTop (𝓝 0) := by
  simp_rw [uniformMapCDF_one]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

end ProbabilityPowering

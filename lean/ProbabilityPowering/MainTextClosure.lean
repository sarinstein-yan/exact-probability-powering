import ProbabilityPowering.BinaryBoundary
import ProbabilityPowering.MainTextCorollaries

set_option autoImplicit false

/-! # Further conclusions stated in the main text

Normalized temperature weights at temperature 1/k are exactly the powered
law. Even a fixed fair binary source has positive stopping tails at every
finite threshold, for both map count and the actual charged oracle calls.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory
open scoped ENNReal Classical

theorem powering_is_temperature_scaling {α : Type*} (p : PMF α)
    (k : ℕ) (hk : 0 < k) (a : α) :
    mass (powered p k hk) a =
      (mass p a) ^ (1 / (1 / (k : ℝ))) /
        ∑' b, (mass p b) ^ (1 / (1 / (k : ℝ))) := by
  simp only [one_div, inv_inv, Real.rpow_natCast, powered_mass, realPowerSum_eq_tsum]

theorem fairBinary_map_tail_positive (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    0 < iidStream (uniformSource 1)
      {ω | (n : WithTop ℕ) < cftpTime (decodedBlocks k (by omega) ω)} := by
  have hp : ∀ x ∈ (uniformSource 1).support, x = (0 : Fin 2) ∨ x = (1 : Fin 2) := by
    intro x _
    fin_cases x <;> simp
  rw [binary_oracle_map_tail (uniformSource 1) (by omega) (0 : Fin 2) 1
    (by decide) hp n]
  norm_num only [uniformSource, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  apply pos_iff_ne_zero.mpr
  apply pow_ne_zero
  apply ne_of_gt
  apply tsub_pos_iff_lt.mpr
  have hpow : ((2 : ℝ≥0∞)⁻¹) ^ k ≤ ((2 : ℝ≥0∞)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  calc
    _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ 2 + ((2 : ℝ≥0∞)⁻¹) ^ 2 := add_le_add hpow hpow
    _ < 1 := by
      have h : ((2 : NNReal)⁻¹) ^ 2 + ((2 : NNReal)⁻¹) ^ 2 < 1 := by norm_num
      simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_inv_two,
        ENNReal.coe_one] using (ENNReal.coe_lt_coe.mpr h)

theorem mapCount_le_stoppedBlockCalls {α : Type*} [DecidableEq α] {k : ℕ}
    (σ : ℕ → CollisionBlock α k) :
    ENat.toENNReal (cftpTime σ) ≤ stoppedBlockCalls σ := by
  rw [← tsum_requestIndicator, stoppedBlockCalls, stoppedCost]
  apply ENNReal.tsum_le_tsum
  intro n
  have hlen : (1 : ℝ≥0∞) ≤ (σ n).word.length := by
    rw [CollisionBlock.word_length]
    exact_mod_cast (show 1 ≤ (σ n).history.length + 1 by omega)
  simpa only [one_mul] using mul_le_mul' hlen (le_refl (requestIndicator cftpTime n σ))

theorem oracle_mapCount_le_calls_ae {α : Type*} [DecidableEq α] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, cftpTime (decodedBlocks k hk ω) ≤ oracleCallTime k ω := by
  filter_upwards [iidStream_ae_oracleCallTime_eq p hk] with ω h
  apply ENat.toENNReal_le.mp
  rw [h]
  exact mapCount_le_stoppedBlockCalls _

theorem fairBinary_oracle_tail_positive (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    0 < iidStream (uniformSource 1) {ω | (n : WithTop ℕ) < oracleCallTime k ω} := by
  apply lt_of_lt_of_le (fairBinary_map_tail_positive k hk n)
  apply measure_mono_ae
  filter_upwards [oracle_mapCount_le_calls_ae (uniformSource 1) k (by omega)] with ω h
  exact fun hw => lt_of_lt_of_le hw h

theorem fairBinary_no_deterministic_call_bound (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ n : ℕ, ∀ᵐ ω ∂iidStream (uniformSource 1), oracleCallTime k ω ≤ n := by
  rintro ⟨n, hn⟩
  have hz : iidStream (uniformSource 1) {ω | (n : WithTop ℕ) < oracleCallTime k ω} = 0 := by
    have h := ae_iff.mp hn
    simpa only [not_le] using h
  exact (ne_of_gt (fairBinary_oracle_tail_positive k hk n)) hz

end ProbabilityPowering

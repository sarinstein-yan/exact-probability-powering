import ProbabilityPowering.RemainingCFTP

set_option autoImplicit false

/-! # One positive source label: one actual map and exactly k observations -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem cftpTime_eq_one_of_first_constant (σ : ℕ → CollisionBlock α k)
    (h : (σ 0).toCollisionMap.exempt = ∅) : cftpTime σ = 1 := by
  apply le_antisymm
  · exact (cftpTime_le_succ_iff σ 0).mpr h
  · exact ENat.one_le_iff_ne_zero.mpr (ne_of_gt (cftpTime_pos σ))

theorem CollisionBlock.constant_of_seen_subset_singleton (B : CollisionBlock α k)
    (hk : 0 < k) (a : α) (h : B.word.toFinset ⊆ {a}) : B = CollisionBlock.constant a k hk := by
  have hw : B.winner = a := by
    apply Finset.mem_singleton.mp
    exact h (by simp [CollisionBlock.word])
  have he : B.toCollisionMap.exempt = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hxw : x ∈ B.word.toFinset := List.mem_toFinset.mpr
      (List.mem_append_left _ ((B.mem_exempt x).mp hx).2)
    have hxa : x = a := Finset.mem_singleton.mp (h hxw)
    exact ((B.mem_exempt x).mp hx).1 (hxa.trans hw.symm)
  simpa only [hw] using (B.exempt_empty_iff_constant hk).mp he

variable [Countable α]

theorem iidBlocks_ae_singleton_cftp (p : PMF α) (hk : 0 < k) (a : α)
    (hp : p.support ⊆ {a}) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk),
      cftpTime σ = 1 ∧ stoppedBlockCalls σ = (k : ℝ≥0∞) := by
  filter_upwards [iidBlocks_ae_seen_subset p hk {a} (by simpa using hp)] with σ hσ
  have hb := (σ 0).constant_of_seen_subset_singleton hk a (hσ 0)
  have ht : cftpTime σ = 1 := cftpTime_eq_one_of_first_constant σ (by
    rw [hb, CollisionBlock.constant_exempt])
  refine ⟨ht, ?_⟩
  rw [stoppedBlockCalls_of_time σ 1 ht]
  change (blockPrefixCalls σ (0 + 1) : ℝ≥0∞) = (k : ℝ≥0∞)
  simp only [blockPrefixCalls_succ, blockPrefixCalls_zero, zero_add,
    hb, CollisionBlock.word_constant, List.length_replicate]

theorem singleton_meanMapCount (p : PMF α) (hk : 0 < k) (a : α)
    (hp : p.support ⊆ {a}) : meanMapCount p k hk = 1 := by
  change (∫⁻ σ, ENat.toENNReal (cftpTime σ) ∂iidStream (collisionBlockLaw p k hk)) = 1
  calc
    _ = ∫⁻ _σ : ℕ → CollisionBlock α k, (1 : ℝ≥0∞) ∂iidStream (collisionBlockLaw p k hk) := by
      apply lintegral_congr_ae
      filter_upwards [iidBlocks_ae_singleton_cftp p hk a hp] with σ hσ
      rw [hσ.1, ENat.toENNReal_one]
    _ = 1 := by simp

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem iidStream_ae_singleton_oracle (p : PMF α) (hk : 0 < k) (a : α)
    (hp : p.support ⊆ {a}) :
    ∀ᵐ ω ∂iidStream p,
      cftpTime (decodedBlocks k hk ω) = 1 ∧ oracleCallTime k ω = (k : ℕ) := by
  have hb := iidBlocks_ae_singleton_cftp p hk a hp
  rw [← decodedBlocks_law p hk] at hb
  have hb' := ae_of_ae_map (measurable_decodedBlocks hk).aemeasurable hb
  filter_upwards [hb', iidStream_ae_oracleCallTime_eq p hk] with ω hω hc
  refine ⟨hω.1, ?_⟩
  apply ENat.toENNReal_inj.mp
  rw [hc, hω.2, ENat.toENNReal_coe]

end ProbabilityPowering

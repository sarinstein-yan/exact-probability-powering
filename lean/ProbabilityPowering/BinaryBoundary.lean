import ProbabilityPowering.ConstantBlock
import ProbabilityPowering.BlockCost
import ProbabilityPowering.RejectionTime
import ProbabilityPowering.UniformCost
import ProbabilityPowering.GroupUniformCost

set_option autoImplicit false

/-!
# The two-label boundary of the actual collision-map sampler

The ambient alphabet may be any countable type, including infinitely many
zero-mass labels. The source is supported in two distinct labels. We identify
the actual stopping rule with the first constant block, prove its one-based
geometric law and cost, and specialize to the fair binary source.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem rejectionTime_eq_succ_iff {β : Type*} (S : Set β) (ω : ℕ → β) (n : ℕ) :
    rejectionTime S ω = (n + 1 : ℕ) ↔ ω ∈ rejectionStepEvent S S n := by
  constructor
  · intro ht
    have hn : (n : WithTop ℕ) < rejectionTime S ω := by rw [ht]; exact_mod_cast Nat.lt_succ_self n
    have hprev := (rejectionTime_gt_iff S ω n).mp hn
    obtain ⟨i, hi, hs⟩ := (rejectionTime_le_iff S ω (n + 1)).mp (le_of_eq ht)
    have hin : i = n := by
      by_contra hne
      exact hprev i (by omega) hs
    exact ⟨hprev, hin ▸ hs⟩
  · rintro ⟨hprev, hs⟩
    have hex : ∃ i, ω i ∈ S := ⟨n, hs⟩
    have hfind : Nat.find hex = n := by
      apply Nat.le_antisymm (Nat.find_min' hex hs)
      by_contra! hn
      exact hprev (Nat.find hex) hn (Nat.find_spec hex)
    simp only [rejectionTime, dif_pos hex, hfind]

theorem iidStream_rejection_mass {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (r : PMF β) (S : Set β) (n : ℕ) :
    iidStream r {ω | rejectionTime S ω = (n + 1 : ℕ)} =
      r.toMeasure Sᶜ ^ n * r.toMeasure S := by
  have he : {ω | rejectionTime S ω = (n + 1 : ℕ)} = rejectionStepEvent S S n := by
    ext ω
    exact rejectionTime_eq_succ_iff S ω n
  rw [he, iidStream_rejection_step]

namespace CollisionBlock

theorem eval_of_mem_word (B : CollisionBlock α k) {a : α} (ha : a ∈ B.word) :
    B.toCollisionMap.eval a = a := by
  by_cases hw : a = B.winner
  · subst a
    exact B.toCollisionMap.eval_winner
  · apply B.toCollisionMap.eval_of_mem
    apply (B.mem_exempt a).mpr
    refine ⟨hw, ?_⟩
    simpa [word, hw] using ha

theorem exempt_empty_iff_constant (hk : 0 < k) (B : CollisionBlock α k) :
    B.toCollisionMap.exempt = ∅ ↔ B = constant B.winner k hk := by
  constructor
  · intro h
    have hh : ∀ a ∈ B.history, a = B.winner := by
      intro a ha
      by_contra hne
      have hx := (B.mem_exempt a).mpr ⟨hne, ha⟩
      simp [h] at hx
    have hr := List.eq_replicate_of_mem hh
    have hl : B.history.length = k - 1 := by
      have hc := B.count_winner
      rw [hr, List.count_replicate_self] at hc
      omega
    apply CollisionBlock.ext
    · simpa only [constant, ← hl] using hr
    · rfl
  · intro h
    calc
      B.toCollisionMap.exempt = (constant B.winner k hk).toCollisionMap.exempt :=
        congrArg (fun C : CollisionBlock α k => C.toCollisionMap.exempt) h
      _ = ∅ := constant_exempt B.winner hk

theorem binary_nonconstant_fixes (B : CollisionBlock α k) (a b : α)
    (hs : ∀ x ∈ B.word, x = a ∨ x = b)
    (hne : B.toCollisionMap.exempt ≠ ∅) :
    B.toCollisionMap.eval a = a ∧ B.toCollisionMap.eval b = b := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hxw, hxh⟩ := (B.mem_exempt x).mp hx
  have hw : B.winner ∈ B.word := by simp [word]
  have hxmem : x ∈ B.word := by simp [word, hxh]
  have ha : a ∈ B.word ∧ b ∈ B.word := by
    rcases hs B.winner hw with hwa | hwb <;> rcases hs x hxmem with hxa | hxb
    · exact False.elim (hxw (hxa.trans hwa.symm))
    · exact ⟨hwa ▸ hw, hxb ▸ hxmem⟩
    · exact ⟨hxa ▸ hxmem, hwb ▸ hw⟩
    · exact False.elim (hxw (hxb.trans hwb.symm))
  exact ⟨B.eval_of_mem_word ha.1, B.eval_of_mem_word ha.2⟩

end CollisionBlock

def constantCollisionEvent : Set (CollisionBlock α k) :=
  {B | B.toCollisionMap.exempt = ∅}

theorem constantCollisionEvent_eq_union (hk : 0 < k) :
    constantCollisionEvent (α := α) (k := k) =
      ⋃ a, {CollisionBlock.constant a k hk} := by
  ext B
  simp only [constantCollisionEvent, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · intro h
    exact ⟨B.winner, (B.exempt_empty_iff_constant hk).mp h⟩
  · rintro ⟨a, rfl⟩
    exact CollisionBlock.constant_exempt a hk

theorem collisionBlockLaw_constant_probability [Countable α] (p : PMF α) (hk : 0 < k) :
    (collisionBlockLaw p k hk).toMeasure constantCollisionEvent = powerSum p k := by
  have hd : Pairwise (fun a b : α => Disjoint
      ({CollisionBlock.constant a k hk} : Set (CollisionBlock α k))
      {CollisionBlock.constant b k hk}) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro B ha hb
    have he : CollisionBlock.constant a k hk = CollisionBlock.constant b k hk := ha.symm.trans hb
    exact hab (congrArg CollisionBlock.winner he)
  rw [constantCollisionEvent_eq_union hk,
    measure_iUnion hd (fun a => measurableSet_singleton (CollisionBlock.constant a k hk))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    collisionBlockLaw_apply, blockMass_constant, powerSum]

theorem backward_blocks_fix (Bs : List (CollisionBlock α k)) (a : α)
    (h : ∀ B ∈ Bs, B.toCollisionMap.eval a = a) :
    CollisionMap.backward (Bs.map CollisionBlock.toCollisionMap) a = a := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, CollisionMap.backward_cons]
    rw [ih (fun C hC => h C (by simp [hC]))]
    exact h B (by simp)

theorem binary_cftpTime_le_iff (σ : ℕ → CollisionBlock α k) (a b : α) (hab : a ≠ b)
    (hs : ∀ i x, x ∈ (σ i).word → x = a ∨ x = b) (n : ℕ) :
    cftpTime σ ≤ n ↔ ∃ i < n, (σ i).toCollisionMap.exempt = ∅ := by
  constructor
  · intro ht
    by_contra! hn
    have hfix : ∀ B ∈ samples σ n,
        B.toCollisionMap.eval a = a ∧ B.toCollisionMap.eval b = b := by
      intro B hB
      simp only [samples, List.mem_ofFn] at hB
      obtain ⟨i, rfl⟩ := hB
      exact (σ i).binary_nonconstant_fixes a b (hs i) (hn i i.isLt).ne_empty
    obtain ⟨c, hc⟩ := constant_of_cftpTime_le σ n ht
    apply hab
    calc
      a = CollisionMap.backward ((samples σ n).map CollisionBlock.toCollisionMap) a :=
        (backward_blocks_fix _ a (fun B hB => (hfix B hB).1)).symm
      _ = c := hc a
      _ = CollisionMap.backward ((samples σ n).map CollisionBlock.toCollisionMap) b := (hc b).symm
      _ = b := backward_blocks_fix _ b (fun B hB => (hfix B hB).2)
  · rintro ⟨i, hi, he⟩
    have hmem : σ i ∈ samples σ n := by
      simp only [samples, List.mem_ofFn]
      exact ⟨⟨i, hi⟩, rfl⟩
    apply cftpTime_le_of_constant σ n (by omega)
    apply CollisionMap.backward_constant_of_member _
      (σ i).toCollisionMap (List.mem_map.mpr ⟨σ i, hmem, rfl⟩) (σ i).winner
    intro x
    exact (σ i).toCollisionMap.eval_of_not_mem (by simp [he])

theorem binary_cftpTime_eq_rejection (σ : ℕ → CollisionBlock α k)
    (a b : α) (hab : a ≠ b)
    (hs : ∀ i x, x ∈ (σ i).word → x = a ∨ x = b) :
    cftpTime σ = rejectionTime constantCollisionEvent σ := by
  apply le_antisymm
  · cases hr : rejectionTime constantCollisionEvent σ with
    | top => exact le_top
    | coe n =>
      apply (binary_cftpTime_le_iff σ a b hab hs n).mpr
      exact (rejectionTime_le_iff constantCollisionEvent σ n).mp (le_of_eq hr)
  · cases ht : cftpTime σ with
    | top => exact le_top
    | coe n =>
      apply (rejectionTime_le_iff constantCollisionEvent σ n).mpr
      exact (binary_cftpTime_le_iff σ a b hab hs n).mp (le_of_eq ht)

theorem iidBlocks_ae_binary_cftpTime_eq [Countable α] (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    ∀ᵐ σ ∂iidStream (collisionBlockLaw p k hk),
      cftpTime σ = rejectionTime constantCollisionEvent σ := by
  filter_upwards [iidStream_ae_mem_support (collisionBlockLaw p k hk)] with σ hσ
  apply binary_cftpTime_eq_rejection σ a b hab
  intro i x hx
  apply hp x
  apply (blockMass_ne_zero_iff p (σ i)).mp
  · simpa only [PMF.mem_support_iff, collisionBlockLaw_apply] using hσ i
  · exact hx

theorem binary_meanMapCount [Countable α] (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    meanMapCount p k hk = (powerSum p k)⁻¹ := by
  rw [meanMapCount]
  calc
    _ = ∫⁻ σ, ENat.toENNReal (rejectionTime constantCollisionEvent σ)
        ∂iidStream (collisionBlockLaw p k hk) := by
      apply lintegral_congr_ae
      filter_upwards [iidBlocks_ae_binary_cftpTime_eq p hk a b hab hp] with σ hσ
      rw [hσ]
    _ = _ := by rw [iidStream_rejection_mean, collisionBlockLaw_constant_probability]

theorem binary_cftpTime_tail [Countable α] (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) (n : ℕ) :
    iidStream (collisionBlockLaw p k hk) {σ | (n : WithTop ℕ) < cftpTime σ} =
      (1 - powerSum p k) ^ n := by
  calc
    _ = iidStream (collisionBlockLaw p k hk)
        {σ | (n : WithTop ℕ) < rejectionTime constantCollisionEvent σ} := by
      apply measure_congr
      filter_upwards [iidBlocks_ae_binary_cftpTime_eq p hk a b hab hp] with σ hσ
      change ((n : WithTop ℕ) < cftpTime σ) =
        ((n : WithTop ℕ) < rejectionTime constantCollisionEvent σ)
      rw [hσ]
    _ = _ := by
      rw [iidStream_rejection_tail, prob_compl_eq_one_sub MeasurableSpace.measurableSet_top,
        collisionBlockLaw_constant_probability]

theorem binary_cftpTime_mass [Countable α] (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) (n : ℕ) :
    iidStream (collisionBlockLaw p k hk) {σ | cftpTime σ = (n + 1 : ℕ)} =
      (1 - powerSum p k) ^ n * powerSum p k := by
  calc
    _ = iidStream (collisionBlockLaw p k hk)
        {σ | rejectionTime constantCollisionEvent σ = (n + 1 : ℕ)} := by
      apply measure_congr
      filter_upwards [iidBlocks_ae_binary_cftpTime_eq p hk a b hab hp] with σ hσ
      change (cftpTime σ = (n + 1 : ℕ)) =
        (rejectionTime constantCollisionEvent σ = (n + 1 : ℕ))
      rw [hσ]
    _ = _ := by
      rw [iidStream_rejection_mass, prob_compl_eq_one_sub MeasurableSpace.measurableSet_top,
        collisionBlockLaw_constant_probability]

theorem powerSum_binary [Countable α] (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    powerSum p k = p a ^ k + p b ^ k := by
  rw [powerSum, tsum_eq_sum (s := {a, b})]
  · simp [hab]
  · intro x hx
    have hx0 : p x = 0 := by
      by_contra hn
      have hs := hp x hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx hs
    simp [hx0, Nat.ne_of_gt hk]

theorem realPowerSum_binary [Countable α] (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    realPowerSum p k = mass p a ^ k + mass p b ^ k := by
  rw [realPowerSum, powerSum_binary p hk a b hab hp,
    ENNReal.toReal_add (ENNReal.pow_ne_top (p.apply_ne_top a))
      (ENNReal.pow_ne_top (p.apply_ne_top b))]
  simp only [ENNReal.toReal_pow, mass]

theorem binary_mass_complement [Countable α] (p : PMF α)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    mass p b = 1 - mass p a := by
  have h := realPowerSum_binary p (k := 1) (by decide) a b hab hp
  have hsum : realPowerSum p 1 = 1 := by
    simp only [realPowerSum_eq_tsum, pow_one, tsum_mass]
  rw [hsum, pow_one, pow_one] at h
  linarith

section OriginalOracle

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem binary_meanOracleCost (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    meanOracleCost p k = meanCollisionTime p k / realPowerSum p k := by
  rw [meanOracleCost_wald p hk, ← meanMapCount_eq_decodedTime p hk,
    binary_meanMapCount p hk a b hab hp]
  simp only [ENNReal.toReal_inv, realPowerSum, div_eq_mul_inv]

theorem binary_oracle_meanMapCount (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω)) ∂iidStream p) =
      (p a ^ k + p b ^ k)⁻¹ := by
  rw [← meanMapCount_eq_decodedTime, binary_meanMapCount p hk a b hab hp,
    powerSum_binary p hk a b hab hp]

theorem binary_oracleCost_mean (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) =
      (∫⁻ ω, ENat.toENNReal (collisionTime k ω) ∂iidStream p) /
        (p a ^ k + p b ^ k) := by
  rw [oracleCost_wald_raw p hk, binary_oracle_meanMapCount p hk a b hab hp,
    div_eq_mul_inv]

theorem binary_oracleCost_mean_ne_top (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    (∫⁻ ω, ENat.toENNReal (oracleCallTime k ω) ∂iidStream p) ≠ ⊤ := by
  rw [binary_oracleCost_mean p hk a b hab hp,
    ← powerSum_binary p hk a b hab hp, div_eq_mul_inv]
  exact ENNReal.mul_ne_top (collisionTime_mean_ne_top p hk)
    (ENNReal.inv_ne_top.mpr (powerSum_ne_zero p k))

theorem binary_oracleCost_real_integrable (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    Integrable (fun ω => (ENat.toENNReal (oracleCallTime k ω)).toReal) (iidStream p) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_stoppingTimeENNReal (oracleCallTime_isStoppingTime k)).aemeasurable
    (binary_oracleCost_mean_ne_top p hk a b hab hp)

theorem binary_oracle_map_tail (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) (n : ℕ) :
    iidStream p {ω | (n : WithTop ℕ) < cftpTime (decodedBlocks k hk ω)} =
      (1 - (p a ^ k + p b ^ k)) ^ n := by
  change iidStream p (decodedBlocks k hk ⁻¹' {σ | (n : WithTop ℕ) < cftpTime σ}) = _
  rw [← Measure.map_apply (measurable_decodedBlocks hk) (measurableSet_cftpTime_tail n),
    decodedBlocks_law, binary_cftpTime_tail p hk a b hab hp n,
    powerSum_binary p hk a b hab hp]

theorem binary_oracle_map_mass (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) (n : ℕ) :
    iidStream p {ω | cftpTime (decodedBlocks k hk ω) = (n + 1 : ℕ)} =
      (1 - (p a ^ k + p b ^ k)) ^ n * (p a ^ k + p b ^ k) := by
  have hm : MeasurableSet {σ : ℕ → CollisionBlock α k | cftpTime σ = (n + 1 : ℕ)} :=
    measurableSet_of_filtration (cftpTime_isStoppingTime.measurableSet_eq (n + 1))
  change iidStream p (decodedBlocks k hk ⁻¹' {σ | cftpTime σ = (n + 1 : ℕ)}) = _
  rw [← Measure.map_apply (measurable_decodedBlocks hk) hm, decodedBlocks_law,
    binary_cftpTime_mass p hk a b hab hp n, powerSum_binary p hk a b hab hp]

theorem binary_meanOracleCost_formula (p : PMF α) (hk : 0 < k)
    (a b : α) (hab : a ≠ b) (hp : ∀ x ∈ p.support, x = a ∨ x = b) :
    meanOracleCost p k = meanCollisionTime p k /
      (mass p a ^ k + (1 - mass p a) ^ k) := by
  rw [binary_meanOracleCost p hk a b hab hp, realPowerSum_binary p hk a b hab hp,
    binary_mass_complement p a b hab hp]

end OriginalOracle

theorem fairBinary_mean_maps (k : ℕ) (hk : 0 < k) :
    (∫⁻ ω, ENat.toENNReal (cftpTime (decodedBlocks k hk ω))
      ∂iidStream (uniformSource 1)).toReal = (2 : ℝ) ^ (k - 1) := by
  rw [← meanMapCount_eq_decodedTime]
  have hp : ∀ x ∈ (uniformSource 1).support, x = (0 : Fin 2) ∨ x = (1 : Fin 2) := by
    intro x _
    fin_cases x <;> simp
  rw [binary_meanMapCount (uniformSource 1) hk (0 : Fin 2) 1 (by decide) hp,
    ENNReal.toReal_inv]
  change (realPowerSum (uniformSource 1) k)⁻¹ = _
  rw [uniformSource_power_sum 1 k hk, inv_inv]
  norm_num

theorem fairBinary_meanOracleCost (k : ℕ) (hk : 0 < k) :
    meanOracleCost (uniformSource 1) k =
      meanCollisionTime (uniformSource 1) k * (2 : ℝ) ^ (k - 1) := by
  rw [meanOracleCost_wald (uniformSource 1) hk, fairBinary_mean_maps k hk]

theorem meanCollisionTime_pos [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hk : 0 < k) :
    0 < meanCollisionTime p k := by
  apply lt_of_lt_of_le _ (meanCollisionTime_bounds p hk).1
  apply div_pos _ (collisionScale_pos p hk)
  apply mul_pos (Real.rpow_pos_of_pos (by positivity) _)
  apply Real.Gamma_pos_of_pos
  positivity

/-- Any source-uniform coefficient for this construction must pass the fair
binary input, and therefore grows at least exponentially in the power. -/
theorem fairBinary_costCoefficient_lower (k : ℕ) (hk : 0 < k) (C : ℝ)
    (hC : meanOracleCost (uniformSource 1) k ≤
      C * meanCollisionTime (uniformSource 1) k) :
    (2 : ℝ) ^ (k - 1) ≤ C := by
  rw [fairBinary_meanOracleCost k hk, mul_comm C] at hC
  exact (mul_le_mul_iff_right₀ (meanCollisionTime_pos (uniformSource 1) hk)).mp hC

end ProbabilityPowering

import ProbabilityPowering.HypergeometricWindow
import ProbabilityPowering.UniformSubsetException
import ProbabilityPowering.UniformMapTailLimit

set_option autoImplicit false

/-! # Exact finite-size identities in the main uniform-square proof -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

theorem hypergeometricAvoidance_product_all {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    (hypergeometricAvoidance N a b).toReal =
      ∏ j ∈ Finset.range b, (1 - (a : ℝ) / ((N : ℝ) - j)) := by
  by_cases h : a + b ≤ N
  · exact hypergeometricAvoidance_product h
  · have hab : N - a < b := by omega
    have ha0 : a ≠ 0 := by omega
    rw [hypergeometricAvoidance_toReal, Nat.choose_eq_zero_of_lt hab, Nat.cast_zero, zero_div]
    symm
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hab)
    rw [Nat.cast_sub ha]
    simp [ha0]

local instance mainUniformFinsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

section Exchangeable
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem SubsetExchangeable.membership_probability (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (a b : α) :
    p.toOuterMeasure {s | a ∈ s} = p.toOuterMeasure {s | b ∈ s} := by
  let e := Equiv.swap a b
  calc
    _ = (p.map e.finsetCongr).toOuterMeasure {s | a ∈ s} :=
      congrArg (fun q : PMF (Finset α) => q.toOuterMeasure {s | a ∈ s}) (hp e).symm
    _ = _ := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext s
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Equiv.finsetCongr_apply,
        Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, he⟩
        have hx' : x = b := by
          have he' := congrArg e.symm he
          simpa [e] using he'
        simpa [hx'] using hx
      · intro hb
        exact ⟨b, hb, Equiv.swap_apply_right a b⟩

theorem SubsetExchangeable.membership_eq_mean_card (p : PMF (Finset α))
    (hp : SubsetExchangeable p) (a : α) :
    p.toOuterMeasure {s | a ∈ s} =
      (∫⁻ s, (s.card : ℝ≥0∞) ∂p.toMeasure) / (Fintype.card α : ℝ≥0∞) := by
  letI : Nonempty α := ⟨a⟩
  have he : (∫⁻ s, (s.card : ℝ≥0∞) ∂p.toMeasure) =
      (Fintype.card α : ℝ≥0∞) * p.toOuterMeasure {s | a ∈ s} := by
    have hs := lintegral_finset_card p.toMeasure id
      (fun b => (Set.to_countable _).measurableSet)
    change (∫⁻ s, (s.card : ℝ≥0∞) ∂p.toMeasure) = _ at hs
    rw [hs, tsum_fintype]
    calc
      _ = ∑ _b : α, p.toOuterMeasure {s | a ∈ s} := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
        exact hp.membership_probability p b a
      _ = _ := by simp
  rw [he, mul_comm]
  exact (ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)).symm

end Exchangeable

def uniformExemptionAlpha (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ B, (B.toCollisionMap.exempt.card : ℝ≥0∞)
    ∂(collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure) / (n + 1 : ℕ)

theorem uniformBlock_exempt_probability_eq_alpha (n : ℕ) (a : Fin (n + 1)) :
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
      {B | a ∈ B.toCollisionMap.exempt} = uniformExemptionAlpha n := by
  let p := uniformBlockExemptLaw (Fin (n + 1)) 2 (by decide)
  have hp := uniformBlockExemptLaw_exchangeable (α := Fin (n + 1)) (by decide : 0 < 2)
  calc
    _ = p.toOuterMeasure {s | a ∈ s} := by
      rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
      rw [show p = uniformBlockExemptLaw (Fin (n + 1)) 2 (by decide) from rfl,
        uniformBlockExemptLaw, PMF.toOuterMeasure_map_apply]
      rfl
    _ = (∫⁻ s, (s.card : ℝ≥0∞) ∂p.toMeasure) / (Fintype.card (Fin (n + 1)) : ℝ≥0∞) :=
      hp.membership_eq_mean_card p a
    _ = _ := by
      unfold p uniformBlockExemptLaw
      rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
        lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
      simp only [Fintype.card_fin, uniformExemptionAlpha, uniformSource]

theorem uniformExemptionAlpha_le (n : ℕ) :
    uniformExemptionAlpha n ≤ ENNReal.ofReal (2 / Real.sqrt ((n : ℝ) + 1)) := by
  rw [← uniformBlock_exempt_probability_eq_alpha n (0 : Fin (n + 1))]
  exact uniformBlock_exempt_probability_le n 0

theorem uniform_pair_separation_le_alpha (n : ℕ) {x z : Fin (n + 1)} (hxz : x ≠ z) :
    (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
      {B | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} ≤ 2 * uniformExemptionAlpha n := by
  have he : {B : CollisionBlock (Fin (n + 1)) 2 | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} =
      {B | x ∈ B.toCollisionMap.exempt} ∪ {B | z ∈ B.toCollisionMap.exempt} := by
    ext B
    exact B.toCollisionMap.eval_ne_eval_iff hxz
  rw [he, two_mul]
  exact (measure_union_le _ _).trans_eq (by rw [uniformBlock_exempt_probability_eq_alpha,
    uniformBlock_exempt_probability_eq_alpha])

theorem uniformExemptionAlpha_ne_top (n : ℕ) : uniformExemptionAlpha n ≠ ⊤ := by
  rw [← uniformBlock_exempt_probability_eq_alpha n (0 : Fin (n + 1))]
  exact measure_ne_top _ _

theorem uniformExemptionAlpha_real_le (n : ℕ) :
    (uniformExemptionAlpha n).toReal ≤ 2 / Real.sqrt ((n : ℝ) + 1) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (uniformExemptionAlpha_le n)

theorem tendsto_uniformExemptionAlpha :
    Tendsto (fun n => (uniformExemptionAlpha n).toReal) atTop (𝓝 0) :=
  squeeze_zero (fun _ => ENNReal.toReal_nonneg) uniformExemptionAlpha_real_le
    (tendsto_uniformSquare_argument 2)

theorem uniformSubsetException_probability_le_alpha (n : ℕ) :
    iidStream (uniformSource n) (uniformSubsetExceptionEvent n) ≤ uniformExemptionAlpha n := by
  let r := collisionBlockLaw (uniformSource n) 2 (by decide)
  let R : CollisionBlock (Fin (n + 1)) 2 → CollisionBlock (Fin (n + 1)) 2 → Prop :=
    fun B C => B.word.toFinset ⊆ C.toCollisionMap.exempt
  have hR (B : CollisionBlock (Fin (n + 1)) 2) :
      r.toMeasure {C | R B C} ≤ uniformExemptionAlpha n := by
    rw [← uniformBlock_exempt_probability_eq_alpha n B.winner]
    apply measure_mono
    intro C hC
    apply hC
    simp [CollisionBlock.word]
  have hp := iidStream_relation_probability_le r R (uniformExemptionAlpha n) hR
  let E : Set (ℕ → CollisionBlock (Fin (n + 1)) 2) := {σ | R (σ 0) (σ 1)}
  have hE : MeasurableSet E := by
    change MeasurableSet ((fun σ : ℕ → CollisionBlock (Fin (n + 1)) 2 => (σ 0, σ 1)) ⁻¹'
      {BC | R BC.1 BC.2})
    exact ((Set.to_countable _).measurableSet).preimage
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  change iidStream (uniformSource n) (decodedBlocks 2 (by decide) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_decodedBlocks (by decide : 0 < 2)) hE, decodedBlocks_law]
  exact hp

def uniformExactPairBound (n : ℕ) : ℝ := 2 * (uniformExemptionAlpha n).toReal

theorem uniformExactPairBound_nonneg (n : ℕ) : 0 ≤ uniformExactPairBound n := by
  unfold uniformExactPairBound
  positivity

theorem uniformExactPairBound_ofReal (n : ℕ) :
    ENNReal.ofReal (uniformExactPairBound n) = 2 * uniformExemptionAlpha n := by
  rw [uniformExactPairBound, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (uniformExemptionAlpha_ne_top n)]

theorem tendsto_uniformExactPairBound : Tendsto uniformExactPairBound atTop (𝓝 0) := by
  simpa only [uniformExactPairBound, mul_zero] using
    tendsto_const_nhds.mul tendsto_uniformExemptionAlpha

theorem uniform_forwardImage_mean_step_of_pair_bound (n m : ℕ) (c : ℝ≥0∞)
    (hc : ∀ x z : Fin (n + 1), x ≠ z →
      (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure
        {B | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} ≤ c) :
    (∫⁻ σ, (((forwardBlockImage σ (m + 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))) ≤
        c * ∫⁻ σ, (((forwardBlockImage σ m).card - 1 : ℕ) : ℝ≥0∞)
          ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide)) := by
  let p := uniformSource n
  let r := collisionBlockLaw p 2 (by decide)
  let μ := iidStream r
  let f := fun σ : ℕ → CollisionBlock (Fin (n + 1)) 2 => forwardBlockImage σ m
  let g := fun σ : ℕ → CollisionBlock (Fin (n + 1)) 2 => σ (m + 1)
  let v : Finset (Fin (n + 1)) × CollisionBlock (Fin (n + 1)) 2 → ℝ≥0∞ :=
    fun w => (((w.1.image w.2.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
  have hf : Measurable f := measurable_forwardBlockImage m
  have hg : Measurable g := measurable_pi_apply (m + 1)
  have hv : Measurable v := measurable_of_countable v
  have hmap : μ.map (fun σ => (f σ, g σ)) = (μ.map f).prod r.toMeasure := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp
      (forwardBlockImage_indep_next p (by decide : 0 < 2) m)]
    congr 1
    exact Measure.infinitePi_map_eval _ (m + 1)
  calc
    _ = ∫⁻ w, v w ∂(μ.map f).prod r.toMeasure := by
      rw [← hmap, lintegral_map hv (hf.prodMk hg)]
      apply lintegral_congr
      intro σ
      rw [forwardBlockImage_succ]
    _ = ∫⁻ σ, ∫⁻ B, v (f σ, B) ∂r.toMeasure ∂μ := by
      rw [lintegral_prod _ hv.aemeasurable, lintegral_map hv.lintegral_prod_right' hf]
    _ ≤ ∫⁻ σ, c * (((forwardBlockImage σ m).card - 1 : ℕ) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro σ
      exact blockImage_excess_mean_le p (by decide) c hc
        (forwardBlockImage σ m) (forwardBlockImage_nonempty σ m)
    _ = _ := by rw [lintegral_const_mul _ (measurable_forwardBlockImage_excess m)]

theorem uniform_forwardImage_geometric_mean_exact (n l : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))) ≤
        4 * ENNReal.ofReal (uniformExactPairBound n) ^ l := by
  induction l with
  | zero =>
    have h := forwardBlockImage_collision_mean_le (uniformSource n) (by decide : 2 ≤ 2)
    norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.sub_self, zero_add,
      show 2 - 1 = 1 by decide, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_cast] at h
    simpa only [Nat.add_zero, pow_zero, mul_one] using h
  | succ l ih =>
    calc
      _ ≤ ENNReal.ofReal (uniformExactPairBound n) *
          ∫⁻ σ, (((forwardBlockImage σ (1 + l)).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw (uniformSource n) 2 (by decide)) := by
        apply uniform_forwardImage_mean_step_of_pair_bound
        intro x z hxz
        rw [uniformExactPairBound_ofReal]
        exact uniform_pair_separation_le_alpha n hxz
      _ ≤ ENNReal.ofReal (uniformExactPairBound n) *
          (4 * ENNReal.ofReal (uniformExactPairBound n) ^ l) := mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ]; ring

theorem uniform_cftpTime_tail_exact (n l : ℕ) :
    iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))
      {σ | (2 + l : ℕ) < cftpTime σ} ≤
        4 * ENNReal.ofReal (uniformExactPairBound n) ^ l := by
  rw [show 2 + l = (1 + l) + 1 by omega, cftpTime_tail_eq_forwardImage]
  apply le_trans _ (uniform_forwardImage_geometric_mean_exact n l)
  apply meas_le_lintegral₀ (measurable_forwardBlockImage_excess (1 + l)).aemeasurable
  intro σ hσ
  have hn : 1 ≤ (forwardBlockImage σ (1 + l)).card - 1 := by
    change 1 < (forwardBlockImage σ (1 + l)).card at hσ
    omega
  exact_mod_cast hn

theorem uniformMapTail_remainder_bound_exact (n : ℕ) :
    (∑' l : ℕ, uniformMapTail n (3 + l)) ≤
      4 * ENNReal.ofReal (uniformExactPairBound n) *
        (1 - ENNReal.ofReal (uniformExactPairBound n))⁻¹ := by
  calc
    _ ≤ ∑' l : ℕ, 4 * ENNReal.ofReal (uniformExactPairBound n) ^ (l + 1) := by
      apply ENNReal.tsum_le_tsum
      intro l
      rw [uniformMapTail_eq_blocks]
      simpa only [show 3 + l = 2 + (l + 1) by omega] using uniform_cftpTime_tail_exact n (l + 1)
    _ = _ := by
      simp_rw [pow_succ, show ∀ a : ℝ≥0∞, 4 * (a * ENNReal.ofReal (uniformExactPairBound n)) =
        (4 * ENNReal.ofReal (uniformExactPairBound n)) * a by intro a; ring]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem uniformMapTailRemainder_le_exact (n : ℕ) (hn : uniformExactPairBound n < 1) :
    uniformMapTailRemainder n ≤
      4 * uniformExactPairBound n / (1 - uniformExactPairBound n) := by
  have he : 1 - ENNReal.ofReal (uniformExactPairBound n) =
      ENNReal.ofReal (1 - uniformExactPairBound n) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (uniformExactPairBound_nonneg n)]
  have hz : ENNReal.ofReal (1 - uniformExactPairBound n) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hn))
  have h := uniformMapTail_remainder_bound_exact n
  rw [he] at h
  have hf : 4 * ENNReal.ofReal (uniformExactPairBound n) *
      (ENNReal.ofReal (1 - uniformExactPairBound n))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hz)
  have hreal := ENNReal.toReal_mono hf h
  simpa only [uniformMapTailRemainder, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (uniformExactPairBound_nonneg n),
    ENNReal.toReal_ofReal (sub_pos.mpr hn).le, div_eq_mul_inv] using hreal

theorem tendsto_uniform_exact_tail_bound :
    Tendsto (fun n => 4 * uniformExactPairBound n / (1 - uniformExactPairBound n))
      atTop (𝓝 0) := by
  simpa only [mul_zero, sub_zero, zero_div] using
    (tendsto_const_nhds.mul tendsto_uniformExactPairBound).div
      (tendsto_const_nhds.sub tendsto_uniformExactPairBound) (by norm_num : (1 : ℝ) - 0 ≠ 0)

theorem uniform_exemption_card_integrable (n : ℕ) :
    Integrable (fun B : CollisionBlock (Fin (n + 1)) 2 =>
      (B.toCollisionMap.exempt.card : ℝ))
      (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (n + 1)
  apply Eventually.of_forall
  intro B
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show B.toCollisionMap.exempt.card ≤ n + 1 by
    simpa only [Fintype.card_fin] using Finset.card_le_univ B.toCollisionMap.exempt)

theorem uniformExemptionAlpha_real_identity (n : ℕ) :
    (uniformExemptionAlpha n).toReal =
      (∫ B : CollisionBlock (Fin (n + 1)) 2, (B.toCollisionMap.exempt.card : ℝ)
        ∂(collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure) / ((n : ℝ) + 1) := by
  rw [uniformExemptionAlpha, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  congr 1
  have h := integral_eq_lintegral_of_nonneg_ae
    (μ := (collisionBlockLaw (uniformSource n) 2 (by decide)).toMeasure)
    (Eventually.of_forall (fun B : CollisionBlock (Fin (n + 1)) 2 =>
      Nat.cast_nonneg B.toCollisionMap.exempt.card))
    (measurable_of_countable (fun B : CollisionBlock (Fin (n + 1)) 2 =>
      (B.toCollisionMap.exempt.card : ℝ))).aestronglyMeasurable
  simpa only [ENNReal.ofReal_natCast] using h.symm

theorem normalized_sizes_eventually_window (a b : ℕ → ℕ) {x y : ℝ}
    (hx : 0 ≤ x)
    (ha : Tendsto (fun n => (a n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 x))
    (hb : Tendsto (fun n => (b n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 y)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop,
      16 * R ^ 2 ≤ (n : ℝ) + 1 ∧
      (a n : ℝ) ≤ R * Real.sqrt ((n : ℝ) + 1) ∧
      (b n : ℝ) ≤ R * Real.sqrt ((n : ℝ) + 1) := by
  let R := max x y + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left x y]
  refine ⟨R, hR, ?_⟩
  have hax : x < R := by dsimp [R]; linarith [le_max_left x y]
  have hby : y < R := by dsimp [R]; linarith [le_max_right x y]
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  filter_upwards [ha.eventually (gt_mem_nhds hax), hb.eventually (gt_mem_nhds hby),
    hn.eventually (eventually_ge_atTop (16 * R ^ 2))] with n hna hnb hlarge
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨hlarge, ((div_lt_iff₀ hs).mp hna).le, ((div_lt_iff₀ hs).mp hnb).le⟩

theorem normalized_size_product (a b n : ℕ) :
    ((a : ℝ) / Real.sqrt ((n : ℝ) + 1)) * ((b : ℝ) / Real.sqrt ((n : ℝ) + 1)) =
      (a : ℝ) * b / ((n : ℝ) + 1) := by
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by positivity)]

theorem hypergeometricAvoidance_normalized_limit (a b : ℕ → ℕ) {x y : ℝ}
    (hx : 0 ≤ x)
    (ha : Tendsto (fun n => (a n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 x))
    (hb : Tendsto (fun n => (b n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 y)) :
    Tendsto (fun n => (hypergeometricAvoidance (n + 1) (a n) (b n)).toReal)
      atTop (𝓝 (Real.exp (-(x * y)))) := by
  obtain ⟨R, hR, hwindow⟩ := normalized_sizes_eventually_window a b hx ha hb
  let v := fun n => Real.exp (-(((a n : ℝ) / Real.sqrt ((n : ℝ) + 1)) *
    ((b n : ℝ) / Real.sqrt ((n : ℝ) + 1))))
  have hv : Tendsto v atTop (𝓝 (Real.exp (-(x * y)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (ha.mul hb).neg
  have herr : Tendsto (fun n =>
      (hypergeometricAvoidance (n + 1) (a n) (b n)).toReal - v n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := (tendsto_uniformSquare_argument (10 * R ^ 3)).eventually (gt_mem_nhds hε)
    filter_upwards [hwindow, he] with n hn hsmall
    rw [Real.dist_eq, sub_zero]
    have h := hypergeometricAvoidance_window_error (N := n + 1) (a := a n) (b := b n)
      (by omega) hR.le (by simpa only [Nat.cast_add, Nat.cast_one] using hn.1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hn.2.1)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hn.2.2)
    have hvn : v n = Real.exp (-((a n : ℝ) * b n / ((n : ℝ) + 1))) := by
      dsimp [v]
      rw [normalized_size_product]
    rw [hvn]
    exact lt_of_le_of_lt (by simpa only [Nat.cast_add, Nat.cast_one] using h) hsmall
  simpa only [sub_add_cancel, zero_add] using herr.add hv
theorem hypergeometricAvoidance_log_window_error {N a b : ℕ} {R : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hlarge : 16 * R ^ 2 ≤ (N : ℝ))
    (ha : (a : ℝ) ≤ R * Real.sqrt (N : ℝ))
    (hb : (b : ℝ) ≤ R * Real.sqrt (N : ℝ)) :
    |Real.log (hypergeometricAvoidance N a b).toReal + (a : ℝ) * b / N| ≤
      10 * R ^ 3 / Real.sqrt (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have hRroot : 4 * R ≤ Real.sqrt (N : ℝ) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hRroot hs.le
  have ha4 : 4 * a ≤ N := by
    have hh : 4 * (a : ℝ) ≤ N := by nlinarith
    exact_mod_cast hh
  have hb4 : 4 * b ≤ N := by
    have hh : 4 * (b : ℝ) ≤ N := by nlinarith
    exact_mod_cast hh
  have hc : 0 ≤ R * Real.sqrt (N : ℝ) := mul_nonneg hR hs.le
  have hfirst : (a : ℝ) ^ 2 * b ≤ (R * Real.sqrt (N : ℝ)) ^ 2 * (R * Real.sqrt (N : ℝ)) :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg a) ha 2) hb (Nat.cast_nonneg b) (sq_nonneg _)
  have hsecond : (a : ℝ) * (b : ℝ) ^ 2 ≤ (R * Real.sqrt (N : ℝ)) * (R * Real.sqrt (N : ℝ)) ^ 2 :=
    mul_le_mul ha (pow_le_pow_left₀ (Nat.cast_nonneg b) hb 2) (sq_nonneg _) hc
  calc
    _ ≤ (8 * (a : ℝ) ^ 2 * b + 2 * a * (b : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
      hypergeometricAvoidance_log_approximation hN ha4 (by omega)
    _ ≤ 10 * (R * Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    _ = _ := by
      have hp : (N : ℝ) ^ 2 = Real.sqrt (N : ℝ) ^ 4 := by
        rw [show Real.sqrt (N : ℝ) ^ 4 = (Real.sqrt (N : ℝ) ^ 2) ^ 2 by ring, hs2]
      rw [hp]
      field_simp


theorem hypergeometric_log_uniform_on_window {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ,
      (a : ℝ) ≤ R * Real.sqrt ((n : ℝ) + 1) →
      (b : ℝ) ≤ R * Real.sqrt ((n : ℝ) + 1) →
      |Real.log (hypergeometricAvoidance (n + 1) a b).toReal +
        (a : ℝ) * b / ((n : ℝ) + 1)| < ε := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have he := (tendsto_uniformSquare_argument (10 * R ^ 3)).eventually (gt_mem_nhds hε)
  filter_upwards [hn.eventually (eventually_ge_atTop (16 * R ^ 2)), he] with n hlarge hsmall
  intro a b ha hb
  have h := hypergeometricAvoidance_log_window_error (N := n + 1) (a := a) (b := b)
    (by omega) hR (by simpa only [Nat.cast_add, Nat.cast_one] using hlarge)
    (by simpa only [Nat.cast_add, Nat.cast_one] using ha)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hb)
  exact lt_of_le_of_lt (by simpa only [Nat.cast_add, Nat.cast_one] using h) hsmall
end ProbabilityPowering

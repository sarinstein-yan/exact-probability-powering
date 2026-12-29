import ProbabilityPowering.PairContraction

set_option autoImplicit false

/-! # Geometric decay of the actual forward-image excess -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

def blockListImage : List (CollisionBlock α k) → Finset α
  | [] => ∅
  | B :: Bs => CollisionMap.forwardImage B.word.toFinset (Bs.map CollisionBlock.toCollisionMap)

theorem blockListImage_samples (σ : ℕ → CollisionBlock α k) (n : ℕ) :
    blockListImage (samples σ (n + 1)) = forwardBlockImage σ n := by
  rw [samples_succ_head]
  rfl

variable [Countable α]

local instance : MeasurableSpace (Finset α) := ⊤
local instance : MeasurableSpace (List (CollisionBlock α k)) := ⊤

theorem measurable_forwardBlockImage (n : ℕ) :
    Measurable (fun σ : ℕ → CollisionBlock α k => forwardBlockImage σ n) := by
  have he : (fun σ : ℕ → CollisionBlock α k => forwardBlockImage σ n) =
      blockListImage ∘ (fun σ => samples σ (n + 1)) := by
    funext σ
    exact (blockListImage_samples σ n).symm
  rw [he]
  exact (measurable_of_countable blockListImage).comp (measurable_samples_top (n + 1))

theorem forwardBlockImage_indep_next (p : PMF α) (hk : 0 < k) (n : ℕ) :
    IndepFun (fun σ => forwardBlockImage σ n) (fun σ => σ (n + 1))
      (iidStream (collisionBlockLaw p k hk)) := by
  have hi := (iidStream_coordinate_indep_samples (collisionBlockLaw p k hk) (n + 1)).comp
    measurable_id (measurable_of_countable blockListImage)
  simpa only [Function.comp_def, id_eq, blockListImage_samples] using hi.symm

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem forwardBlockImage_mean_step (p : PMF α) (hk : 0 < k) (n : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (n + 1)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k hk)) ≤
        ENNReal.ofReal (pairContractionRho k) *
          ∫⁻ σ, (((forwardBlockImage σ n).card - 1 : ℕ) : ℝ≥0∞)
            ∂iidStream (collisionBlockLaw p k hk) := by
  let r := collisionBlockLaw p k hk
  let μ := iidStream r
  let f := fun σ : ℕ → CollisionBlock α k => forwardBlockImage σ n
  let g := fun σ : ℕ → CollisionBlock α k => σ (n + 1)
  let v : Finset α × CollisionBlock α k → ℝ≥0∞ :=
    fun w => (((w.1.image w.2.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
  have hf : Measurable f := measurable_forwardBlockImage n
  have hg : Measurable g := measurable_pi_apply (n + 1)
  have hv : Measurable v := measurable_of_countable v
  have hmap : μ.map (fun σ => (f σ, g σ)) = (μ.map f).prod r.toMeasure := by
    have hi := forwardBlockImage_indep_next p hk n
    rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hi]
    congr 1
    exact Measure.infinitePi_map_eval _ (n + 1)
  calc
    (∫⁻ σ, (((forwardBlockImage σ (n + 1)).card - 1 : ℕ) : ℝ≥0∞) ∂μ) =
        ∫⁻ w, v w ∂(μ.map f).prod r.toMeasure := by
      rw [← hmap, lintegral_map hv (hf.prodMk hg)]
      apply lintegral_congr
      intro σ
      rw [forwardBlockImage_succ]
    _ = ∫⁻ σ, ∫⁻ B, v (f σ, B) ∂r.toMeasure ∂μ := by
      rw [lintegral_prod _ hv.aemeasurable, lintegral_map hv.lintegral_prod_right' hf]
    _ ≤ ∫⁻ σ, ENNReal.ofReal (pairContractionRho k) *
        (((forwardBlockImage σ n).card - 1 : ℕ) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro σ
      exact blockImage_uniform_excess_mean_le p hk (forwardBlockImage σ n) (forwardBlockImage_nonempty σ n)
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_forwardBlockImage_excess n)]

theorem forwardBlockImage_geometric_mean_le (p : PMF α) (hk : 2 ≤ k) (l : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (k - 1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k (by omega))) ≤
        (((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) * ENNReal.ofReal (pairContractionRho k) ^ l := by
  induction l with
  | zero => simpa using forwardBlockImage_collision_mean_le p hk
  | succ l ih =>
    calc
      (∫⁻ σ, (((forwardBlockImage σ (k - 1 + (l + 1))).card - 1 : ℕ) : ℝ≥0∞)
          ∂iidStream (collisionBlockLaw p k (by omega))) ≤
          ENNReal.ofReal (pairContractionRho k) *
            ∫⁻ σ, (((forwardBlockImage σ (k - 1 + l)).card - 1 : ℕ) : ℝ≥0∞)
              ∂iidStream (collisionBlockLaw p k (by omega)) := by
        simpa only [Nat.add_assoc] using forwardBlockImage_mean_step p (by omega) (k - 1 + l)
      _ ≤ ENNReal.ofReal (pairContractionRho k) *
          ((((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) * ENNReal.ofReal (pairContractionRho k) ^ l) :=
        mul_le_mul' le_rfl ih
      _ = _ := by rw [pow_succ]; ring

theorem forwardBlockImage_geometric_mean_ne_top (p : PMF α) (hk : 2 ≤ k) (l : ℕ) :
    (∫⁻ σ, (((forwardBlockImage σ (k - 1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream (collisionBlockLaw p k (by omega))) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (forwardBlockImage_geometric_mean_le p hk l)
  exact ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.pow_ne_top (by simp)⟩)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem forwardBlockImage_geometric_real_integrable (p : PMF α) (hk : 2 ≤ k) (l : ℕ) :
    Integrable (fun σ : ℕ → CollisionBlock α k =>
      (((forwardBlockImage σ (k - 1 + l)).card - 1 : ℕ) : ℝ))
      (iidStream (collisionBlockLaw p k (by omega))) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (measurable_forwardBlockImage_excess (α := α) (k := k) (k - 1 + l)).aemeasurable
    (forwardBlockImage_geometric_mean_ne_top p hk l)
  simpa only [ENNReal.toReal_natCast] using h

theorem oracle_forwardBlockImage_geometric_mean_le (p : PMF α) (hk : 2 ≤ k) (l : ℕ) :
    (∫⁻ ω, (((forwardBlockImage (decodedBlocks k (by omega) ω) (k - 1 + l)).card - 1 : ℕ) : ℝ≥0∞)
      ∂iidStream p) ≤
        (((k - 2 : ℕ) : ℝ≥0∞) + (k : ℝ≥0∞) ^ k) * ENNReal.ofReal (pairContractionRho k) ^ l := by
  have h := forwardBlockImage_geometric_mean_le p hk l
  rw [← decodedBlocks_law p (by omega),
    lintegral_map (measurable_forwardBlockImage_excess (k - 1 + l))
      (measurable_decodedBlocks (by omega))] at h
  exact h

end ProbabilityPowering

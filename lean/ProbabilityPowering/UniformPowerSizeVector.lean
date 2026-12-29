import ProbabilityPowering.UniformPowerSeenMean
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

set_option autoImplicit false

/-! # The actual joint normalized size vector and its independent limit -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Classical

theorem iidStream_finiteFeatures_law {β γ : Type*} [Countable β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (p : PMF β) (m : ℕ) (F : Fin m → β → γ) :
    (iidStream p).map (fun ω i => F i (ω i)) =
      Measure.pi (fun i => (p.map (F i)).toMeasure) := by
  have hi := (iIndepFun.precomp (g := fun i : Fin m => (i : ℕ)) Fin.val_injective
    (iidStream_independent p)).comp F (fun _ => measurable_of_countable _)
  have hm (i : Fin m) : Measurable (fun ω : ℕ → β => F i (ω i)) :=
    (measurable_of_countable (F i)).comp (measurable_pi_apply _)
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi]
  congr 1
  funext i
  change (iidStream p).map ((F i) ∘ (fun ω : ℕ → β => ω (i : ℕ))) = _
  rw [← Measure.map_map (measurable_of_countable (F i)) (measurable_pi_apply (i : ℕ)),
    iidStream, Measure.infinitePi_map_eval, PMF.toMeasure_map _ _ (measurable_of_countable _)]

def uniformPowerSizeFeature (n k : ℕ) (i : ℕ) (B : CollisionBlock (Fin (n + 1)) k) : ℝ :=
  if i = 0 then (B.word.toFinset.card : ℝ) / uniformPowerScale n k
    else (B.toCollisionMap.exempt.card : ℝ) / uniformPowerScale n k

def uniformPowerSizeVectorLaw (n k m : ℕ) (hk : 0 < k) : ProbabilityMeasure (Fin m → ℝ) :=
  ⟨(iidStream (collisionBlockLaw (uniformSource n) k hk)).map
      (fun ω i => uniformPowerSizeFeature n k i (ω i)),
    Measure.isProbabilityMeasure_map (measurable_pi_lambda _ (fun i : Fin m =>
      (measurable_of_countable (uniformPowerSizeFeature n k i)).comp
        (measurable_pi_apply (i : ℕ)))).aemeasurable⟩

theorem uniformPowerSizeVectorLaw_eq_pi (n k m : ℕ) (hk : 0 < k) :
    uniformPowerSizeVectorLaw n k m hk = ProbabilityMeasure.pi
      (fun i : Fin m => if (i : ℕ) = 0 then uniformPowerSeenSizeLaw n k hk
        else uniformPowerExemptSizeLaw n k hk) := by
  apply Subtype.ext
  change (iidStream (collisionBlockLaw (uniformSource n) k hk)).map
      (fun ω (i : Fin m) => uniformPowerSizeFeature n k i (ω i)) = _
  rw [iidStream_finiteFeatures_law]
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  by_cases hi : (i : ℕ) = 0
  · simp only [if_pos hi]
    change ((collisionBlockLaw (uniformSource n) k hk).map _).toMeasure =
      (collisionBlockLaw (uniformSource n) k hk).toMeasure.map _
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]
    congr 2
    funext B
    simp only [uniformPowerSizeFeature, hi, if_true]
  · simp only [if_neg hi]
    change ((collisionBlockLaw (uniformSource n) k hk).map _).toMeasure =
      (collisionBlockLaw (uniformSource n) k hk).toMeasure.map _
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]
    congr 2
    funext B
    simp only [uniformPowerSizeFeature, if_neg hi]

theorem tendsto_uniformPowerSizeVectorLaw (k m : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerSizeVectorLaw n k m (by omega)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin m => powerWeibullLaw k))) := by
  simp only [uniformPowerSizeVectorLaw_eq_pi]
  apply (ProbabilityMeasure.continuous_pi.tendsto (fun _ : Fin m => powerWeibullLaw k)).comp
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : (i : ℕ) = 0
  · simpa only [if_pos hi] using tendsto_uniformPowerSeenSizeLaw k hk
  · simpa only [if_neg hi] using tendsto_uniformPowerExemptSizeLaw k hk

theorem oracle_uniformPowerSizeVector_law (n k m : ℕ) (hk : 0 < k) :
    (iidStream (uniformSource n)).map
      (fun ω (i : Fin m) => uniformPowerSizeFeature n k i (decodedBlocks k hk ω i)) =
      (uniformPowerSizeVectorLaw n k m hk : Measure (Fin m → ℝ)) := by
  have hf : Measurable (fun σ : ℕ → CollisionBlock (Fin (n + 1)) k =>
      fun i : Fin m => uniformPowerSizeFeature n k i (σ i)) :=
    measurable_pi_lambda _ (fun i : Fin m =>
      (measurable_of_countable (uniformPowerSizeFeature n k i)).comp (measurable_pi_apply (i : ℕ)))
  have h := Measure.map_map hf (measurable_decodedBlocks hk)
    (μ := iidStream (uniformSource n))
  rw [decodedBlocks_law] at h
  exact h.symm

end ProbabilityPowering

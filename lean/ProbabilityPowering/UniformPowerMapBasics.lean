import ProbabilityPowering.UniformPowerImageLimit
import ProbabilityPowering.TailMean

set_option autoImplicit false

/-! # General-power map counts on the original uniform oracle -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

local instance powerCountFinsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

def uniformPowerMapCount (n k : ℕ) (hk : 0 < k) (ω : ℕ → Fin (n + 1)) : WithTop ℕ :=
  cftpTime (decodedBlocks k hk ω)

def uniformPowerMapTail (n k : ℕ) (hk : 0 < k) (m : ℕ) : ℝ≥0∞ :=
  iidStream (uniformSource n) {ω | (m : ℕ) < uniformPowerMapCount n k hk ω}

def uniformPowerMapCDF (n k : ℕ) (hk : 0 < k) (m : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real {ω | uniformPowerMapCount n k hk ω ≤ (m : ℕ)}

def uniformPowerMapMass (n k : ℕ) (hk : 0 < k) (m : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real {ω | uniformPowerMapCount n k hk ω = (m : ℕ)}

theorem measurableSet_uniformPowerMapTail (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    MeasurableSet {ω | (m : ℕ) < uniformPowerMapCount n k hk ω} :=
  (measurableSet_cftpTime_tail m).preimage (measurable_decodedBlocks hk)

theorem measurableSet_uniformPowerMapCDF (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    MeasurableSet {ω | uniformPowerMapCount n k hk ω ≤ (m : ℕ)} := by
  simpa only [Set.compl_setOf, not_lt] using (measurableSet_uniformPowerMapTail n k hk m).compl

theorem uniformPowerMapTail_eq_blocks (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    uniformPowerMapTail n k hk m = iidStream (collisionBlockLaw (uniformSource n) k hk)
      {σ | (m : ℕ) < cftpTime σ} := by
  rw [← decodedBlocks_law (uniformSource n) hk,
    Measure.map_apply (measurable_decodedBlocks hk) (measurableSet_cftpTime_tail m)]
  rfl

theorem uniformPowerMapTail_le_one (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    uniformPowerMapTail n k hk m ≤ 1 := prob_le_one

theorem uniformPowerMapTail_ne_top (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    uniformPowerMapTail n k hk m ≠ ⊤ := measure_ne_top _ _

theorem uniformPowerMapCDF_eq_one_sub_tail (n k : ℕ) (hk : 0 < k) (m : ℕ) :
    uniformPowerMapCDF n k hk m = 1 - (uniformPowerMapTail n k hk m).toReal := by
  have he : {ω | uniformPowerMapCount n k hk ω ≤ (m : ℕ)} =
      {ω | (m : ℕ) < uniformPowerMapCount n k hk ω}ᶜ := by ext ω; simp
  rw [uniformPowerMapCDF, he, measureReal_compl (measurableSet_uniformPowerMapTail n k hk m),
    probReal_univ]
  rfl

theorem uniformPowerMapTail_zero (n k : ℕ) (hk : 0 < k) :
    uniformPowerMapTail n k hk 0 = 1 := by
  have he : {ω | (0 : ℕ) < uniformPowerMapCount n k hk ω} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact cftpTime_pos _
  rw [uniformPowerMapTail, he, measure_univ]

theorem uniformPowerMapCDF_critical (n k : ℕ) (hk : 0 < k) :
    uniformPowerMapCDF n k hk k = (iidStream (uniformSource n)).real
      {ω | (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card = 1} := by
  let E := {ω : ℕ → Fin (n + 1) |
    (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card = 1}
  have hE : MeasurableSet E :=
    ((Set.to_countable {S : Finset (Fin (n + 1)) | S.card = 1}).measurableSet).preimage
      ((measurable_forwardBlockImage (k - 1)).comp (measurable_decodedBlocks hk))
  have ht : uniformPowerMapTail n k hk k = iidStream (uniformSource n) Eᶜ := by
    rw [uniformPowerMapTail_eq_blocks]
    have htmap := cftpTime_tail_eq_forwardImage (uniformSource n) hk (k - 1)
    rw [Nat.sub_add_cancel hk] at htmap
    rw [htmap]
    have hm : MeasurableSet {σ : ℕ → CollisionBlock (Fin (n + 1)) k |
        1 < (forwardBlockImage σ (k - 1)).card} :=
      ((Set.to_countable {S : Finset (Fin (n + 1)) | 1 < S.card}).measurableSet).preimage
        (measurable_forwardBlockImage (k - 1))
    rw [← decodedBlocks_law (uniformSource n) hk,
      Measure.map_apply (measurable_decodedBlocks hk) hm]
    congr 1
    ext ω
    have hp := Finset.card_pos.mpr (forwardBlockImage_nonempty (decodedBlocks k hk ω) (k - 1))
    change (1 < (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card) ↔
      ¬ (forwardBlockImage (decodedBlocks k hk ω) (k - 1)).card = 1
    omega
  rw [uniformPowerMapCDF_eq_one_sub_tail, ht]
  change 1 - (iidStream (uniformSource n)).real Eᶜ = _
  rw [measureReal_compl hE, probReal_univ]
  change 1 - (1 - (iidStream (uniformSource n)).real E) = (iidStream (uniformSource n)).real E
  ring

theorem tendsto_uniformPowerMapCDF_critical (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n => uniformPowerMapCDF n k (by omega) k) atTop
      (𝓝 (uniformPowerCoalescenceConstant k)) := by
  simpa only [uniformPowerMapCDF_critical] using tendsto_uniformOracle_critical_singleton k hk

theorem uniformPowerMapTail_tsum (n k : ℕ) (hk : 0 < k) :
    ∑' m : ℕ, uniformPowerMapTail n k hk m = meanMapCount (uniformSource n) k hk := by
  simp_rw [uniformPowerMapTail_eq_blocks]
  exact (meanMapCount_eq_tsum_tail (uniformSource n) hk).symm

end ProbabilityPowering

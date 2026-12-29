import ProbabilityPowering.UniformTwoBlockSingleton
import ProbabilityPowering.TailMean

set_option autoImplicit false

/-! # Distribution functions for the actual uniform oracle's map count -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

local instance uniformCountFinsetMeasurable {α : Type*} : MeasurableSpace (Finset α) := ⊤

/-- The original oracle decoded into collision blocks and stopped by the existing CFTP rule. -/
def uniformMapCount (n : ℕ) (ω : ℕ → Fin (n + 1)) : WithTop ℕ :=
  cftpTime (decodedBlocks 2 (by decide) ω)

def uniformMapTail (n m : ℕ) : ℝ≥0∞ :=
  iidStream (uniformSource n) {ω | (m : ℕ) < uniformMapCount n ω}

def uniformMapCDF (n m : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real {ω | uniformMapCount n ω ≤ (m : ℕ)}

def uniformMapMass (n m : ℕ) : ℝ :=
  (iidStream (uniformSource n)).real {ω | uniformMapCount n ω = (m : ℕ)}

theorem measurableSet_uniformMapTail (n m : ℕ) :
    MeasurableSet {ω | (m : ℕ) < uniformMapCount n ω} :=
  (measurableSet_cftpTime_tail m).preimage (measurable_decodedBlocks (by decide : 0 < 2))

theorem measurableSet_uniformMapCDF (n m : ℕ) :
    MeasurableSet {ω | uniformMapCount n ω ≤ (m : ℕ)} := by
  simpa only [Set.compl_setOf, not_lt] using (measurableSet_uniformMapTail n m).compl

theorem uniformMapTail_eq_blocks (n m : ℕ) :
    uniformMapTail n m = iidStream (collisionBlockLaw (uniformSource n) 2 (by decide))
      {σ | (m : ℕ) < cftpTime σ} := by
  rw [← decodedBlocks_law (uniformSource n) (by decide),
    Measure.map_apply (measurable_decodedBlocks (by decide)) (measurableSet_cftpTime_tail m)]
  rfl

theorem uniformMapTail_le_one (n m : ℕ) : uniformMapTail n m ≤ 1 := prob_le_one

theorem uniformMapTail_ne_top (n m : ℕ) : uniformMapTail n m ≠ ⊤ := measure_ne_top _ _

theorem uniformMapCDF_eq_one_sub_tail (n m : ℕ) :
    uniformMapCDF n m = 1 - (uniformMapTail n m).toReal := by
  have he : {ω | uniformMapCount n ω ≤ (m : ℕ)} =
      {ω | (m : ℕ) < uniformMapCount n ω}ᶜ := by ext ω; simp
  rw [uniformMapCDF, he, measureReal_compl (measurableSet_uniformMapTail n m), probReal_univ]
  rfl

theorem uniformMapTail_zero (n : ℕ) : uniformMapTail n 0 = 1 := by
  have he : {ω | (0 : ℕ) < uniformMapCount n ω} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact cftpTime_pos _
  rw [uniformMapTail, he, measure_univ]

theorem uniformMapCDF_zero (n : ℕ) : uniformMapCDF n 0 = 0 := by
  rw [uniformMapCDF_eq_one_sub_tail, uniformMapTail_zero]
  norm_num

theorem uniformMapMass_succ (n m : ℕ) :
    uniformMapMass n (m + 1) = uniformMapCDF n (m + 1) - uniformMapCDF n m := by
  have he : {ω | uniformMapCount n ω = (m + 1 : ℕ)} =
      {ω | uniformMapCount n ω ≤ (m + 1 : ℕ)} \ {ω | uniformMapCount n ω ≤ (m : ℕ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_diff]
    cases uniformMapCount n ω with
    | top =>
      constructor
      · intro h; exact False.elim (WithTop.top_ne_coe h)
      · rintro ⟨h, _⟩; exact False.elim ((not_le.mpr (WithTop.coe_lt_top (m + 1))) h)
    | coe t =>
      change ((t : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ)) ↔
        (t : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) ∧ ¬ (t : WithTop ℕ) ≤ (m : WithTop ℕ)
      constructor
      · intro h
        have he : t = m + 1 := WithTop.coe_inj.mp h
        subst t
        exact ⟨le_rfl, not_le.mpr (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m))⟩
      · rintro ⟨hle, hn⟩
        have hle' : t ≤ m + 1 := WithTop.coe_le_coe.mp hle
        have hn' : ¬ t ≤ m := fun h => hn (WithTop.coe_le_coe.mpr h)
        have he : t = m + 1 := by omega
        exact congrArg (fun q : ℕ => (q : WithTop ℕ)) he
  have hs : {ω | uniformMapCount n ω ≤ (m : ℕ)} ⊆
      {ω | uniformMapCount n ω ≤ (m + 1 : ℕ)} :=
    fun ω hω => by
      change uniformMapCount n ω ≤ (m + 1 : ℕ)
      exact hω.trans (WithTop.coe_le_coe.mpr (Nat.le_succ m))
  rw [uniformMapMass, he, measureReal_diff (μ := iidStream (uniformSource n)) hs
    (measurableSet_uniformMapCDF n m)]
  rfl

theorem uniformMapCDF_two (n : ℕ) :
    uniformMapCDF n 2 = uniformTwoBlockSingletonProbability n := by
  have ht : uniformMapTail n 2 =
      iidStream (uniformSource n) (uniformTwoBlockSingletonEvent n)ᶜ := by
    rw [uniformMapTail_eq_blocks, cftpTime_tail_eq_forwardImage (uniformSource n) (by decide) 1]
    have hm : MeasurableSet {σ : ℕ → CollisionBlock (Fin (n + 1)) 2 |
        1 < (forwardBlockImage σ 1).card} :=
      ((Set.to_countable {S : Finset (Fin (n + 1)) | 1 < S.card}).measurableSet).preimage
        (measurable_forwardBlockImage 1)
    rw [← decodedBlocks_law (uniformSource n) (by decide),
      Measure.map_apply (measurable_decodedBlocks (by decide)) hm]
    congr 1
    ext ω
    have hp := Finset.card_pos.mpr (forwardBlockImage_nonempty (decodedBlocks 2 (by decide) ω) 1)
    change (1 < (forwardBlockImage (decodedBlocks 2 (by decide) ω) 1).card) ↔
      ¬ (forwardBlockImage (decodedBlocks 2 (by decide) ω) 1).card = 1
    omega
  rw [uniformMapCDF_eq_one_sub_tail, ht]
  change 1 - (iidStream (uniformSource n)).real (uniformTwoBlockSingletonEvent n)ᶜ = _
  rw [measureReal_compl (measurableSet_uniformTwoBlockSingletonEvent n), probReal_univ]
  unfold uniformTwoBlockSingletonProbability
  ring

theorem tendsto_uniformMapCDF_two :
    Tendsto (fun n => uniformMapCDF n 2) atTop (𝓝 (1 / 3 : ℝ)) := by
  simpa only [uniformMapCDF_two] using tendsto_uniformTwoBlockSingletonProbability

theorem uniformMapTail_tsum (n : ℕ) :
    ∑' m : ℕ, uniformMapTail n m = meanMapCount (uniformSource n) 2 (by decide) := by
  simp_rw [uniformMapTail_eq_blocks]
  exact (meanMapCount_eq_tsum_tail (uniformSource n) (by decide)).symm

end ProbabilityPowering

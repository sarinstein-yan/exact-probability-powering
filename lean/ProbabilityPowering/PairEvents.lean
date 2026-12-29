import ProbabilityPowering.PoissonMarking
import ProbabilityPowering.BlockCost

set_option autoImplicit false

/-!
# Fixed-time count events that force the actual first block to merge a pair

The deterministic arguments use a finite prefix of the original sample stream.
The probability transfer uses the proved count law of that stream's common clock.
-/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α] {k : ℕ}

theorem readCollisionBlock_count_le (hk : 0 < k) (ω : ℕ → α) (n : ℕ)
    (hr : ∃ a, k ≤ (samples ω n).count a) (a : α) :
    (readCollisionBlock k hk ω).word.count a ≤ (samples ω n).count a := by
  have hb : blockExists k ω := exists_collisionBlock_of_reaches ω hk ⟨n, hr⟩
  have hp := readCollisionBlock_mem_prefix hk ω hb
  have hlen : (readCollisionBlock k hk ω).word.length ≤ n := by
    have h := (collisionTime_le_iff ω k n).mpr hr
    rw [collisionTime_eq_block_length _ ω hp] at h
    exact_mod_cast h
  have hc := samples_count_mono ω a hlen
  dsimp only at hc
  rwa [(mem_prefixEvent_iff ω _).mp hp] at hc

theorem CollisionBlock.eval_eq_winner_of_count_zero (B : CollisionBlock α k) (a : α)
    (ha : B.word.count a = 0) : B.toCollisionMap.eval a = B.winner := by
  apply B.toCollisionMap.eval_of_not_mem
  intro hm
  have hh := ((B.mem_exempt a).mp hm).2
  have hw : a ∈ B.word := List.mem_append_left _ hh
  have hp : 0 < B.word.count a := List.count_pos_iff.mpr hw
  omega

def pairAbsentCollision (k : ℕ) (x z : α) : Set (α → ℕ) :=
  {c | c x = 0 ∧ c z = 0 ∧ ∃ a, k ≤ c a}

def pairWinnerCollision (k : ℕ) (x z : α) : Set (α → ℕ) :=
  {c | k ≤ c x ∧ c z = 0 ∧ ∀ a, a ≠ x → a ≠ z → c a < k}

theorem pairAbsentCollision_merges (hk : 0 < k) (ω : ℕ → α) (n : ℕ) (x z : α)
    (h : wordCounts (samples ω n) ∈ pairAbsentCollision k x z) :
    (readCollisionBlock k hk ω).toCollisionMap.eval x =
      (readCollisionBlock k hk ω).toCollisionMap.eval z := by
  obtain ⟨hx, hz, hr⟩ := h
  have hcx := readCollisionBlock_count_le hk ω n hr x
  have hcz := readCollisionBlock_count_le hk ω n hr z
  change (samples ω n).count x = 0 at hx
  change (samples ω n).count z = 0 at hz
  have hbx : (readCollisionBlock k hk ω).word.count x = 0 := by omega
  have hbz : (readCollisionBlock k hk ω).word.count z = 0 := by omega
  rw [CollisionBlock.eval_eq_winner_of_count_zero _ x hbx,
    CollisionBlock.eval_eq_winner_of_count_zero _ z hbz]

theorem pairWinnerCollision_merges (hk : 0 < k) (ω : ℕ → α) (n : ℕ) (x z : α)
    (h : wordCounts (samples ω n) ∈ pairWinnerCollision k x z) :
    (readCollisionBlock k hk ω).toCollisionMap.eval x =
      (readCollisionBlock k hk ω).toCollisionMap.eval z := by
  obtain ⟨hx, hz, hrest⟩ := h
  have hr : ∃ a, k ≤ (samples ω n).count a := ⟨x, hx⟩
  let B := readCollisionBlock k hk ω
  have hw : B.winner = x := by
    by_contra hw
    have hc := readCollisionBlock_count_le hk ω n hr B.winner
    change B.word.count B.winner ≤ (samples ω n).count B.winner at hc
    rw [B.count_word_winner] at hc
    by_cases hwz : B.winner = z
    · rw [hwz] at hc
      change (samples ω n).count z = 0 at hz
      omega
    · exact (Nat.not_le.mpr (hrest B.winner hw hwz)) hc
  have hcz := readCollisionBlock_count_le hk ω n hr z
  change (samples ω n).count z = 0 at hz
  have hbz : B.word.count z = 0 := by change B.word.count z ≤ _ at hcz; omega
  change B.toCollisionMap.eval x = B.toCollisionMap.eval z
  rw [B.eval_eq_winner_of_count_zero z hbz, ← hw]
  exact B.toCollisionMap.eval_winner

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem measurableSet_pairAbsentCollision (k : ℕ) (x z : α) :
    MeasurableSet (pairAbsentCollision k x z) := by
  have hu : MeasurableSet {c : α → ℕ | ∃ a, k ≤ c a} := by
    have he : {c : α → ℕ | ∃ a, k ≤ c a} = ⋃ a : α, {c : α → ℕ | k ≤ c a} := by
      ext c
      simp
    rw [he]
    exact MeasurableSet.iUnion (fun a => measurableSet_le measurable_const (measurable_pi_apply a))
  exact (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).inter
    ((measurableSet_eq_fun (measurable_pi_apply z) measurable_const).inter hu)

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem measurableSet_pairWinnerCollision (k : ℕ) (x z : α) :
    MeasurableSet (pairWinnerCollision k x z) := by
  have hu : MeasurableSet {c : α → ℕ | ∀ a, a ≠ x → a ≠ z → c a < k} := by
    have he : {c : α → ℕ | ∀ a, a ≠ x → a ≠ z → c a < k} =
        ⋂ a : α, ⋂ _ : a ≠ x, ⋂ _ : a ≠ z, {c : α → ℕ | c a < k} := by
      ext c
      simp
    rw [he]
    exact MeasurableSet.iInter (fun a => MeasurableSet.iInter (fun _ =>
      MeasurableSet.iInter (fun _ => measurableSet_lt (measurable_pi_apply a) measurable_const)))
  exact (measurableSet_le measurable_const (measurable_pi_apply x)).inter
    ((measurableSet_eq_fun (measurable_pi_apply z) measurable_const).inter hu)

theorem poissonCountEvent_le_block_merge (p : PMF α) (hk : 0 < k) (t : ℝ≥0)
    (x z : α) (E : Set (α → ℕ)) (hE : MeasurableSet E)
    (hmerge : ∀ (ω : ℕ → α) (n : ℕ), wordCounts (samples ω n) ∈ E →
      (readCollisionBlock k hk ω).toCollisionMap.eval x =
        (readCollisionBlock k hk ω).toCollisionMap.eval z) :
    poissonCountsLaw (sourceRates p) t E ≤
      (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z} := by
  let C : Set (CollisionBlock α k) := {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z}
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  rw [← clockedOracle_labelCounts_poisson p t, Measure.map_apply (measurable_clockLabelCounts t) hE]
  have hm : (clockedOracleLaw p).map (fun w => readCollisionBlock k hk w.1) =
      (collisionBlockLaw p k hk).toMeasure := by
    change (clockedOracleLaw p).map (readCollisionBlock k hk ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_readCollisionBlock hk) measurable_fst]
    rw [clockedOracleLaw, (measurePreserving_fst (μ := iidStream p) (ν := exponentialClocks)).map_eq]
    exact readCollisionBlock_law p hk
  change _ ≤ (collisionBlockLaw p k hk).toMeasure C
  have hmf : Measurable (fun w : (ℕ → α) × (ℕ → ℝ) => readCollisionBlock k hk w.1) :=
    (measurable_readCollisionBlock hk).comp measurable_fst
  rw [← hm, Measure.map_apply hmf hC]
  apply measure_mono
  intro w hw
  exact hmerge w.1 (ENat.toNat (clockCount w.2 t)) hw

theorem pairAbsentCollision_probability_le_merge (p : PMF α) (hk : 0 < k)
    (t : ℝ≥0) (x z : α) :
    poissonCountsLaw (sourceRates p) t (pairAbsentCollision k x z) ≤
      (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z} :=
  poissonCountEvent_le_block_merge p hk t x z _ (measurableSet_pairAbsentCollision k x z)
    (fun ω n => pairAbsentCollision_merges hk ω n x z)

theorem pairWinnerCollision_probability_le_merge (p : PMF α) (hk : 0 < k)
    (t : ℝ≥0) (x z : α) :
    poissonCountsLaw (sourceRates p) t (pairWinnerCollision k x z) ≤
      (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z} :=
  poissonCountEvent_le_block_merge p hk t x z _ (measurableSet_pairWinnerCollision k x z)
    (fun ω n => pairWinnerCollision_merges hk ω n x z)

end ProbabilityPowering

import ProbabilityPowering.RemainingMapMean
import ProbabilityPowering.UniformFinitePositive

set_option autoImplicit false

/-! # Remaining-map means indexed by cardinality

The source remains the original uniform law on the entire alphabet. The
cardinality reduction is proved from the actual finite-prefix probabilities.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical

def cardinalityRepresentative (α : Type*) [DecidableEq α] [Fintype α] (m : ℕ) : Finset α :=
  if h : m ≤ Fintype.card α then
    Classical.choose (Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
      (by simpa only [Finset.card_univ] using h))
  else ∅

theorem cardinalityRepresentative_card (α : Type*) [DecidableEq α] [Fintype α]
    (m : ℕ) (hm : m ≤ Fintype.card α) : (cardinalityRepresentative α m).card = m := by
  unfold cardinalityRepresentative
  rw [dif_pos hm]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset α)) (by simpa only [Finset.card_univ] using hm))).2

variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {k : ℕ}

theorem uniform_remainingMapTail_card (hk : 0 < k) (n : ℕ) (S : Finset α) :
    remainingMapTail (PMF.uniformOfFintype α) hk S n =
      remainingMapTail (PMF.uniformOfFintype α) hk (cardinalityRepresentative α S.card) n := by
  induction n generalizing S with
  | zero =>
    rw [remainingMapTail_zero, remainingMapTail_zero,
      cardinalityRepresentative_card α S.card (Finset.card_le_univ S)]
  | succ n ih =>
    have hstep (U : Finset α) : remainingMapTail (PMF.uniformOfFintype α) hk U (n + 1) =
        ∑' ℓ, uniformCardinalityKernel α k hk U.card ℓ *
          remainingMapTail (PMF.uniformOfFintype α) hk (cardinalityRepresentative α ℓ) n := by
      rw [remainingMapTail_succ]
      calc
        _ = ∑' B : CollisionBlock α k, (collisionBlockLaw (PMF.uniformOfFintype α) k hk) B *
            remainingMapTail (PMF.uniformOfFintype α) hk
              (cardinalityRepresentative α (U.image B.toCollisionMap.eval).card) n := by
          apply tsum_congr
          intro B
          rw [ih (U.image B.toCollisionMap.eval)]
        _ = _ := by
          rw [pmf_tsum_map_observable (collisionBlockLaw (PMF.uniformOfFintype α) k hk)
            (fun B => (U.image B.toCollisionMap.eval).card)
            (fun ℓ => remainingMapTail (PMF.uniformOfFintype α) hk
              (cardinalityRepresentative α ℓ) n)]
          simp only [uniformCardinalityKernel_actual_law hk U]
    rw [hstep, hstep, cardinalityRepresentative_card α S.card (Finset.card_le_univ S)]

def uniformRemainingMean (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) (m : ℕ) : ℝ≥0∞ :=
  remainingMapMean (PMF.uniformOfFintype α) hk (cardinalityRepresentative α m)

def uniformRemainingMaps (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) (m : ℕ) : ℝ := (uniformRemainingMean α k hk m).toReal

theorem uniform_remainingMapMean_card (hk : 0 < k) (S : Finset α) :
    remainingMapMean (PMF.uniformOfFintype α) hk S = uniformRemainingMean α k hk S.card := by
  unfold uniformRemainingMean
  rw [remainingMapMean_eq_tsum_tail, remainingMapMean_eq_tsum_tail]
  exact tsum_congr (fun n => uniform_remainingMapTail_card hk n S)

theorem uniformRemainingMean_ne_top (hk : 0 < k) (m : ℕ) :
    uniformRemainingMean α k hk m ≠ ⊤ := remainingMapMean_ne_top _ hk _

theorem uniformRemainingMean_zero (hk : 0 < k) : uniformRemainingMean α k hk 0 = 0 := by
  apply remainingMapMean_zero
  rw [cardinalityRepresentative_card α 0 (Nat.zero_le _)]
  omega

theorem uniformRemainingMean_one (hk : 0 < k) : uniformRemainingMean α k hk 1 = 0 := by
  apply remainingMapMean_zero
  rw [cardinalityRepresentative_card α 1 (Fintype.card_pos (α := α))]

theorem uniform_remainingMapMean_first_step (hk : 0 < k) (S : Finset α) :
    remainingMapMean (PMF.uniformOfFintype α) hk S = (if 1 < S.card then 1 else 0) +
      ∑' ℓ, uniformCardinalityKernel α k hk S.card ℓ * uniformRemainingMean α k hk ℓ := by
  rw [remainingMapMean_first_step]
  congr 1
  simp_rw [uniform_remainingMapMean_card hk]
  rw [pmf_tsum_map_observable]
  simp only [uniformCardinalityKernel_actual_law hk S]

theorem uniformRemainingMean_first_step (hk : 0 < k) (m : ℕ) (hm : m ≤ Fintype.card α) :
    uniformRemainingMean α k hk m = (if 1 < m then 1 else 0) +
      ∑ ℓ ∈ Finset.range (m + 1),
        uniformCardinalityKernel α k hk m ℓ * uniformRemainingMean α k hk ℓ := by
  rw [uniformRemainingMean, uniform_remainingMapMean_first_step,
    cardinalityRepresentative_card α m hm]
  congr 1
  apply tsum_eq_sum
  intro ℓ hℓ
  rw [uniformCardinalityKernel_eq_zero_of_gt hk m ℓ (by
    simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hℓ), zero_mul]

theorem uniformRemainingMaps_zero (hk : 0 < k) : uniformRemainingMaps α k hk 0 = 0 := by
  simp only [uniformRemainingMaps, uniformRemainingMean_zero, ENNReal.toReal_zero]

theorem uniformRemainingMaps_one (hk : 0 < k) : uniformRemainingMaps α k hk 1 = 0 := by
  simp only [uniformRemainingMaps, uniformRemainingMean_one, ENNReal.toReal_zero]

theorem uniformRemainingMaps_nonneg (hk : 0 < k) (m : ℕ) :
    0 ≤ uniformRemainingMaps α k hk m := ENNReal.toReal_nonneg

theorem uniformRemainingMaps_first_step (hk : 0 < k) (m : ℕ)
    (hm : 2 ≤ m) (hmN : m ≤ Fintype.card α) :
    uniformRemainingMaps α k hk m = 1 + ∑ ℓ ∈ Finset.range (m + 1),
      (uniformCardinalityKernel α k hk m ℓ).toReal * uniformRemainingMaps α k hk ℓ := by
  have he := uniformRemainingMean_first_step (α := α) hk m hmN
  rw [if_pos (by omega : 1 < m)] at he
  have hfin (ℓ : ℕ) : uniformCardinalityKernel α k hk m ℓ *
      uniformRemainingMean α k hk ℓ ≠ ⊤ :=
    ENNReal.mul_ne_top (uniformCardinalityKernel_ne_top hk m ℓ hmN)
      (uniformRemainingMean_ne_top hk ℓ)
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr (fun ℓ _ => hfin ℓ)),
    ENNReal.toReal_one, ENNReal.toReal_sum (fun ℓ _ => hfin ℓ)] at hreal
  simpa only [ENNReal.toReal_mul, uniformRemainingMaps] using hreal

/-- The paper's exact finite-size recursion, for the actual remaining-map mean. -/
theorem uniformRemainingMaps_recursion (hk : 0 < k) (m : ℕ)
    (hm : 2 ≤ m) (hmN : m ≤ Fintype.card α) :
    uniformRemainingMaps α k hk m =
      (1 + ∑ ℓ ∈ Finset.range m,
        (uniformCardinalityKernel α k hk m ℓ).toReal * uniformRemainingMaps α k hk ℓ) /
      (1 - (uniformCardinalityKernel α k hk m m).toReal) := by
  have he := uniformRemainingMaps_first_step (α := α) hk m hm hmN
  rw [Finset.sum_range_succ] at he
  apply (eq_div_iff (ne_of_gt (uniformCardinalityKernel_denominator_pos hk m hm hmN))).mpr
  linarith

end ProbabilityPowering

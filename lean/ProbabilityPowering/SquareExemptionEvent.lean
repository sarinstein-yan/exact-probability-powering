import ProbabilityPowering.IndependentRandomTime
import ProbabilityPowering.BlockOccurrence

set_option autoImplicit false

/-! # The square-block exemption event at the first outside collision -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

variable {α : Type*} [DecidableEq α]

theorem CollisionBlock.square_mem_exempt_iff_count (B : CollisionBlock α 2) (a : α) :
    a ∈ B.toCollisionMap.exempt ↔ B.word.count a = 1 := by
  by_cases ha : a = B.winner
  · subst a
    simp only [B.mem_exempt, ne_eq, not_true_eq_false, false_and, B.count_word_winner]
    decide
  · have hc := B.count_word_other ha
    have he : B.word.count a = B.history.count a := by
      simp [CollisionBlock.word, Ne.symm ha]
    rw [B.mem_exempt, and_iff_right ha, ← List.count_pos_iff, ← he]
    omega

theorem collisionTime_le_subcollectionCollisionTime (ω : ℕ → α) (k : ℕ) (S : Set α) :
    collisionTime k ω ≤ subcollectionCollisionTime k S ω := by
  simpa only [subcollectionCollisionTime_univ] using
    subcollectionCollisionTime_antitone ω k (subset_univ S)

theorem subcollectionCollisionTime_eq_block_length {k : ℕ} (B : CollisionBlock α k)
    (ω : ℕ → α) (hB : ω ∈ prefixEvent B.word) (S : Set α) (hw : B.winner ∈ S) :
    subcollectionCollisionTime k S ω = B.word.length := by
  apply le_antisymm
  · apply (subcollectionCollisionTime_le_iff ω k B.word.length S).mpr
    exact ⟨B.winner, hw, by rw [(mem_prefixEvent_iff ω _).mp hB, B.count_word_winner]⟩
  · rw [← collisionTime_eq_block_length B ω hB]
    exact collisionTime_le_subcollectionCollisionTime ω k S

theorem square_block_count_at_outside_index (B : CollisionBlock α 2) (ω : ℕ → α)
    (hB : ω ∈ prefixEvent B.word) (a : α) (n : ℕ)
    (hn : subcollectionCollisionTime 2 (({a} : Set α)ᶜ) ω = n) :
    B.word.count a = 1 ↔ (samples ω n).count a = 1 := by
  by_cases ha : B.winner = a
  · have hl := collisionTime_le_subcollectionCollisionTime ω 2 (({a} : Set α)ᶜ)
    rw [collisionTime_eq_block_length B ω hB, hn] at hl
    have hlen : B.word.length ≤ n := by exact_mod_cast hl
    have hc := samples_count_mono ω a hlen
    dsimp only at hc
    rw [(mem_prefixEvent_iff ω _).mp hB, ← ha, B.count_word_winner] at hc
    rw [← ha, B.count_word_winner]
    omega
  · have ht := subcollectionCollisionTime_eq_block_length B ω hB (({a} : Set α)ᶜ)
      (by simpa using ha)
    have hlen : n = B.word.length := by rw [hn] at ht; exact_mod_cast ht
    rw [hlen, (mem_prefixEvent_iff ω _).mp hB]

theorem clockCount_at_prefix {ξ : ℕ → ℝ} (hξ : ValidClocks ξ) (n : ℕ) :
    clockCount ξ (clockPrefix ξ n) = n := by
  have hnonneg : 0 ≤ clockPrefix ξ n := clockPrefix_nonneg (fun i => (hξ.1 i).le) n
  apply (clockCount_eq_iff (fun i => (hξ.1 i).le) hnonneg n).mpr
  refine ⟨le_rfl, ?_⟩
  rw [clockPrefix_succ]
  exact lt_add_of_pos_right _ (hξ.1 n)

theorem square_exempt_iff_outside_clock_count (B : CollisionBlock α 2)
    {z : (ℕ → α) × (ℕ → ℝ)} (hB : z.1 ∈ prefixEvent B.word)
    (hξ : ValidClocks z.2) (a : α) :
    a ∈ B.toCollisionMap.exempt ↔
      clockLabelCounts (clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z).toReal z a = 1 := by
  rw [B.square_mem_exempt_iff_count a]
  cases ht : subcollectionCollisionTime 2 (({a} : Set α)ᶜ) z.1 with
  | coe n =>
    have hc := clockedTime_of_eq_prefix (subcollectionCollisionTime 2 (({a} : Set α)ᶜ))
      z n ht (fun i => (hξ.1 i).le)
    change clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z = _ at hc
    rw [hc, ENNReal.toReal_ofReal (clockPrefix_nonneg (fun i => (hξ.1 i).le) n),
      clockLabelCounts_of_count _ z n (clockCount_at_prefix hξ n)]
    exact square_block_count_at_outside_index B z.1 hB a n ht
  | top =>
    have hw : B.winner = a := by
      by_contra ha
      have hn := subcollectionCollisionTime_eq_block_length B z.1 hB (({a} : Set α)ᶜ)
        (by simpa using ha)
      rw [ht] at hn
      exact WithTop.top_ne_coe hn
    have hc := clockedTime_top_of_valid
      (subcollectionCollisionTime 2 (({a} : Set α)ᶜ)) z.1 hξ ht
    change clockedSubcollectionTime 2 (({a} : Set α)ᶜ) z = ⊤ at hc
    rw [hc, ENNReal.toReal_top, ← hw, B.count_word_winner]
    have hzero : clockLabelCounts 0 z B.winner = 0 := by
      change (samples z.1 (arrivalNumber 0 z.2)).count B.winner = 0
      rw [arrivalNumber_zero hξ]
      rfl
    rw [hzero]
    decide

end ProbabilityPowering

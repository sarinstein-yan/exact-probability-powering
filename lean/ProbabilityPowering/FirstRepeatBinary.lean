import ProbabilityPowering.MainTextCorollaries
import ProbabilityPowering.BinaryCollisionBounds

set_option autoImplicit false

/-! # The exact binary first-repeat law

The three winning words are exhaustive, not merely a lower-bound event.
The result is transferred to the first stopped block of the original IID oracle.
-/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set
open scoped ENNReal Classical

theorem binary_square_winning_blocks (B : CollisionBlock Bool 2) (h : B.winner = true) :
    B = biasBlockAA ∨ B = biasBlockABA ∨ B = biasBlockBAA := by
  have hl := list_length_eq_binary_counts B.history true false (by decide)
    (fun x _ => by cases x <;> simp)
  have ht := B.below true
  have hf := B.below false
  have hc := B.count_winner
  rw [h] at hc
  have hlen : B.history.length ≤ 2 := by omega
  rcases B with ⟨w, y, hw, hb⟩
  dsimp only at h hc hlen
  subst y
  cases w with
  | nil => simp at hc
  | cons x xs =>
    cases xs with
    | nil =>
      cases x
      · simp at hc
      · exact Or.inl (CollisionBlock.ext rfl rfl)
    | cons z zs =>
      have hz : zs = [] := by
        have : zs.length = 0 := by simp only [List.length_cons] at hlen; omega
        exact List.eq_nil_of_length_eq_zero this
      subst zs
      cases x <;> cases z
      · simp at hc
      · exact Or.inr (Or.inr (CollisionBlock.ext rfl rfl))
      · exact Or.inr (Or.inl (CollisionBlock.ext rfl rfl))
      · simp at hc

theorem binary_firstRepeat_ennreal (p : PMF Bool) :
    ((collisionBlockLaw p 2 (by decide)).map CollisionBlock.winner) true =
      p true * p true + p true * p false * p true + p false * p true * p true := by
  rw [PMF.map_apply, tsum_eq_sum (s := {biasBlockAA, biasBlockABA, biasBlockBAA})]
  · simp [collisionBlockLaw_apply, blockMass, CollisionBlock.word,
      wordWeight, biasBlockAA, biasBlockABA, biasBlockBAA, mul_assoc, add_assoc]
  · intro B hB
    have hw : true ≠ B.winner := by
      intro hw
      rcases binary_square_winning_blocks B hw.symm with rfl | rfl | rfl <;> simp at hB
    simp [hw]

theorem binary_firstRepeat_mass (p : PMF Bool) :
    mass ((collisionBlockLaw p 2 (by decide)).map CollisionBlock.winner) true =
      mass p true ^ 2 * (3 - 2 * mass p true) := by
  have hs : mass p true + mass p false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using tsum_mass p
  rw [mass, binary_firstRepeat_ennreal]
  have ht := p.apply_ne_top true
  have hf := p.apply_ne_top false
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul]
  change mass p true * mass p true + mass p true * mass p false * mass p true +
    mass p false * mass p true * mass p true = _
  have hf : mass p false = 1 - mass p true := by linarith
  rw [hf]
  ring

theorem binary_firstRepeat_actual (p : PMF Bool) :
    (iidStream p {ω | (readCollisionBlock 2 (by decide) ω).winner = true}).toReal =
      mass p true ^ 2 * (3 - 2 * mass p true) := by
  rw [firstCollisionWinner_probability]
  exact binary_firstRepeat_mass p

theorem binary_squared_mass (p : PMF Bool) :
    mass (powered p 2 (by decide)) true =
      mass p true ^ 2 / (mass p true ^ 2 + (1 - mass p true) ^ 2) := by
  rw [powered_mass, realPowerSum_eq_tsum, tsum_fintype, Fintype.sum_bool]
  have hs : mass p true + mass p false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using tsum_mass p
  have hf : mass p false = 1 - mass p true := by linarith
  rw [hf]

theorem binary_firstRepeat_fair (p : PMF Bool) (hp : mass p true = 1 / 2) :
    (iidStream p {ω | (readCollisionBlock 2 (by decide) ω).winner = true}).toReal =
      mass (powered p 2 (by decide)) true := by
  rw [binary_firstRepeat_actual, binary_squared_mass, hp]
  norm_num

end ProbabilityPowering

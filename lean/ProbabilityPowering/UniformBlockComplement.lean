import ProbabilityPowering.CollisionImageCard
import ProbabilityPowering.HypergeometricCard

set_option autoImplicit false

/-! # Uniform block complements and their exact intersection law

The complement is formed inside the original finite label universe.
The source law remains uniform on that universe at every image size.
-/

noncomputable section
namespace ProbabilityPowering
open scoped ENNReal Classical
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem finsetCongr_complement (e : Equiv.Perm α) (s : Finset α) :
    e.finsetCongr sᶜ = (e.finsetCongr s)ᶜ := by
  ext x
  simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Finset.mem_compl]

theorem SubsetExchangeable.complement (p : PMF (Finset α)) (hp : SubsetExchangeable p) :
    SubsetExchangeable (p.map (fun s => sᶜ)) := by
  intro e
  rw [PMF.map_comp]
  have he : (fun s : Finset α => e.finsetCongr sᶜ) =
      (fun s => (e.finsetCongr s)ᶜ) := funext (finsetCongr_complement e)
  change p.map (fun s => e.finsetCongr sᶜ) = _
  rw [he]
  exact (PMF.map_comp e.finsetCongr p (fun s => sᶜ)).symm.trans
    (congrArg (PMF.map (fun s : Finset α => sᶜ)) (hp e))

variable [Nonempty α] {k : ℕ}

def uniformBlockDistinctLaw (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) : PMF ℕ :=
  (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map (fun B => B.word.toFinset.card)

def uniformBlockComplementLaw (α : Type*) [DecidableEq α] [Fintype α] [Nonempty α]
    (k : ℕ) (hk : 0 < k) : PMF (Finset α) :=
  (collisionBlockLaw (PMF.uniformOfFintype α) k hk).map (fun B => B.toCollisionMap.exemptᶜ)

theorem uniformBlockComplementLaw_exchangeable (hk : 0 < k) :
    SubsetExchangeable (uniformBlockComplementLaw α k hk) := by
  have he : uniformBlockComplementLaw α k hk =
      (uniformBlockExemptLaw α k hk).map (fun s => sᶜ) := by
    rw [uniformBlockExemptLaw, PMF.map_comp]
    rfl
  rw [he]
  exact (uniformBlockExemptLaw_exchangeable hk).complement _

theorem uniformBlockDistinctLaw_zero (hk : 0 < k) : uniformBlockDistinctLaw α k hk 0 = 0 := by
  rw [uniformBlockDistinctLaw, PMF.map_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro B
  have h : (0 : ℕ) ≠ B.word.toFinset.card := by
    rw [B.seen_card_eq_exempt_add_one]
    omega
  simp only [if_neg h]

theorem uniformBlockDistinctLaw_eq_zero_of_gt (hk : 0 < k) (d : ℕ)
    (hd : Fintype.card α < d) : uniformBlockDistinctLaw α k hk d = 0 := by
  rw [uniformBlockDistinctLaw, PMF.map_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro B
  have h : d ≠ B.word.toFinset.card := by
    have hc := Finset.card_le_univ B.word.toFinset
    omega
  simp only [if_neg h]

theorem uniformBlock_complement_card_mass (hk : 0 < k) (d : ℕ)
    (hdN : d ≤ Fintype.card α) :
    (uniformBlockComplementLaw α k hk).map Finset.card (Fintype.card α - d + 1) =
      uniformBlockDistinctLaw α k hk d := by
  rw [uniformBlockComplementLaw, PMF.map_comp, uniformBlockDistinctLaw,
    PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro B
  have he : Fintype.card α - d + 1 = B.toCollisionMap.exemptᶜ.card ↔
      d = B.word.toFinset.card := by
    rw [B.complement_card_eq]
    have hc := Finset.card_le_univ B.word.toFinset
    omega
  simp only [Function.comp_apply, he]
  split_ifs <;> rfl

theorem uniformBlock_complement_joint (hk : 0 < k) (S : Finset α) (d r : ℕ)
    (hdN : d ≤ Fintype.card α) :
    (collisionBlockLaw (PMF.uniformOfFintype α) k hk).toOuterMeasure
      {B | B.word.toFinset.card = d ∧ (S ∩ B.toCollisionMap.exemptᶜ).card = r} =
      uniformBlockDistinctLaw α k hk d *
        hypergeometricMass (Fintype.card α) S.card (Fintype.card α - d + 1) r := by
  calc
    _ = (uniformBlockComplementLaw α k hk).toOuterMeasure
        {t | t.card = Fintype.card α - d + 1 ∧ (S ∩ t).card = r} := by
      rw [uniformBlockComplementLaw, PMF.toOuterMeasure_map_apply]
      congr 1
      ext B
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hc := Finset.card_le_univ B.word.toFinset
      rw [B.complement_card_eq]
      omega
    _ = (uniformBlockComplementLaw α k hk).map Finset.card (Fintype.card α - d + 1) *
        hypergeometricMass (Fintype.card α) S.card (Fintype.card α - d + 1) r :=
      (uniformBlockComplementLaw_exchangeable hk).intersection_card_probability _ S _ r
    _ = _ := by rw [uniformBlock_complement_card_mass hk d hdN]

end ProbabilityPowering

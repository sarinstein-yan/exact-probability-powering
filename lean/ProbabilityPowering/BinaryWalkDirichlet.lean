import ProbabilityPowering.BinaryWalkPotential

set_option autoImplicit false

/-! # Uniqueness of the finite binary Dirichlet problem

The maximum principle propagates a maximum to an absorbing boundary.
No solution formula or probabilistic recurrence is assumed here.
-/

noncomputable section
namespace ProbabilityPowering
open scoped Classical ENNReal

theorem binaryWalk_subharmonic_nonpos (L : ℕ) (u d : ℝ)
    (hu : 0 < u) (hd : 0 ≤ d) (hs : u + d = 1)
    (f : Fin (L + 1) → ℝ) (hb : ∀ i, binaryWalkBoundary L i → f i ≤ 0)
    (hh : ∀ i, ¬ binaryWalkBoundary L i →
      f i ≤ u * f (binaryWalkStep L i 0) + d * f (binaryWalkStep L i 1))
    (i : Fin (L + 1)) : f i ≤ 0 := by
  have hm : ∀ n j, L - j.val = n → (∀ z, f z ≤ f j) → f j ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj _
      apply hb j
      right
      have hlt := j.isLt
      omega
    | succ n ih =>
      intro j hj hmax
      by_cases hjb : binaryWalkBoundary L j
      · exact hb j hjb
      · have hju := hmax (binaryWalkStep L j 0)
        have hjd := hmax (binaryWalkStep L j 1)
        have hrec := hh j hjb
        have hsum := congrArg (fun z : ℝ => z * f j) hs
        have hdown := mul_le_mul_of_nonneg_left hjd hd
        have he : f (binaryWalkStep L j 0) = f j := by nlinarith
        have hv := binaryWalkStep_up L j hjb
        have hlt := j.isLt
        have hnext : L - (binaryWalkStep L j 0).val = n := by omega
        have h := ih (binaryWalkStep L j 0) hnext (fun z => by rw [he]; exact hmax z)
        rwa [he] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact (hj i (Finset.mem_univ i)).trans (hm (L - j.val) j rfl
    (fun z => hj z (Finset.mem_univ z)))

theorem binaryWalk_dirichlet_unique (L : ℕ) (u d : ℝ)
    (hu : 0 < u) (hd : 0 ≤ d) (hs : u + d = 1)
    (f g : Fin (L + 1) → ℝ)
    (hb : ∀ i, binaryWalkBoundary L i → f i = g i)
    (hf : ∀ i, ¬ binaryWalkBoundary L i →
      f i = u * f (binaryWalkStep L i 0) + d * f (binaryWalkStep L i 1))
    (hg : ∀ i, ¬ binaryWalkBoundary L i →
      g i = u * g (binaryWalkStep L i 0) + d * g (binaryWalkStep L i 1)) : f = g := by
  have hle (f g : Fin (L + 1) → ℝ)
      (hb : ∀ i, binaryWalkBoundary L i → f i = g i)
      (hf : ∀ i, ¬ binaryWalkBoundary L i →
        f i = u * f (binaryWalkStep L i 0) + d * f (binaryWalkStep L i 1))
      (hg : ∀ i, ¬ binaryWalkBoundary L i →
        g i = u * g (binaryWalkStep L i 0) + d * g (binaryWalkStep L i 1)) :
      ∀ i, f i ≤ g i := by
    intro i
    have h := binaryWalk_subharmonic_nonpos L u d hu hd hs (fun j => f j - g j)
      (fun j hj => by dsimp; rw [hb j hj]; simp)
      (fun j hj => by dsimp; rw [hf j hj, hg j hj]; ring_nf; exact le_refl _) i
    linarith
  funext i
  exact le_antisymm (hle f g hb hf hg i)
    (hle g f (fun j hj => (hb j hj).symm) hg hf i)

theorem binaryWalkMean_real_first_step (p : PMF (Fin 2)) (L : ℕ) (i : Fin (L + 1)) :
    (binaryWalkMean p L i).toReal = (if binaryWalkBoundary L i then 0 else 1) +
      (p 0).toReal * (binaryWalkMean p L (binaryWalkStep L i 0)).toReal +
      (p 1).toReal * (binaryWalkMean p L (binaryWalkStep L i 1)).toReal := by
  have h := congrArg ENNReal.toReal (binaryWalkMean_first_step p L i)
  rw [Fin.sum_univ_two] at h
  have hz : (if binaryWalkBoundary L i then (0 : ℝ≥0∞) else 1) ≠ ⊤ := by
    split_ifs <;> simp
  have hu := ENNReal.mul_ne_top (p.apply_ne_top 0)
    (binaryWalkMean_finite p L (binaryWalkStep L i 0))
  have hd := ENNReal.mul_ne_top (p.apply_ne_top 1)
    (binaryWalkMean_finite p L (binaryWalkStep L i 1))
  rw [ENNReal.toReal_add hz (ENNReal.add_ne_top.mpr ⟨hu, hd⟩),
    ENNReal.toReal_add hu hd, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have he : (if binaryWalkBoundary L i then (0 : ℝ≥0∞) else 1).toReal =
      if binaryWalkBoundary L i then (0 : ℝ) else 1 := by split_ifs <;> simp
  rw [he] at h
  simpa only [add_assoc] using h

def binaryWalkFairPotential (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  i.val * ((L : ℝ) - i.val)

theorem binaryWalkFairPotential_boundary (L : ℕ) (i : Fin (L + 1))
    (hi : binaryWalkBoundary L i) : binaryWalkFairPotential L i = 0 := by
  rcases hi with hi | hi <;> simp [binaryWalkFairPotential, hi]

theorem binaryWalkFairPotential_recurrence (L : ℕ) (i : Fin (L + 1))
    (hi : ¬ binaryWalkBoundary L i) :
    binaryWalkFairPotential L i = 1 +
      (1 / 2 : ℝ) * binaryWalkFairPotential L (binaryWalkStep L i 0) +
      (1 / 2 : ℝ) * binaryWalkFairPotential L (binaryWalkStep L i 1) := by
  have hn : 1 ≤ i.val := by simp only [binaryWalkBoundary, not_or] at hi; omega
  simp only [binaryWalkFairPotential, binaryWalkStep_up L i hi,
    binaryWalkStep_down L i hi, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn]
  ring

theorem binaryWalk_fair_mean (p : PMF (Fin 2)) (hp : (p 0).toReal = 1 / 2)
    (L : ℕ) (i : Fin (L + 1)) :
    (binaryWalkMean p L i).toReal = binaryWalkFairPotential L i := by
  have hp1 : (p 1).toReal = 1 / 2 := by have h := binary_pmf_real_sum p; linarith
  let f := fun j => (binaryWalkMean p L j).toReal - binaryWalkFairPotential L j
  have hf : f = fun _ => 0 := by
    apply binaryWalk_dirichlet_unique L (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    · intro j hj
      simp only [f, binaryWalkMean_boundary p L j hj, ENNReal.toReal_zero,
        binaryWalkFairPotential_boundary L j hj, sub_self]
    · intro j hj
      have hm := binaryWalkMean_real_first_step p L j
      rw [if_neg hj, hp, hp1] at hm
      have hv := binaryWalkFairPotential_recurrence L j hj
      dsimp [f]
      linarith
    · intro j _; ring
  have h := congrFun hf i
  dsimp [f] at h
  linarith

theorem binaryWalk_fair_mean_from_zero (p : PMF (Fin 2)) (hp : (p 0).toReal = 1 / 2)
    (k : ℕ) : (binaryWalkMean p (2 * k) ⟨k, by omega⟩).toReal = (k : ℝ) ^ 2 := by
  rw [binaryWalk_fair_mean p hp]
  simp only [binaryWalkFairPotential, Nat.cast_mul, Nat.cast_ofNat]
  ring

end ProbabilityPowering

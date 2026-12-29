import ProbabilityPowering.PairScale
import ProbabilityPowering.MapContraction

set_option autoImplicit false

/-! # The manuscript's explicit positive pair-contraction constants -/

noncomputable section

namespace ProbabilityPowering

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical

def collisionHit (k : ℕ) (x : ℝ) : ℝ := 1 - collisionPhi k x

theorem collisionHit_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ collisionHit k x :=
  sub_nonneg.mpr (collisionPhi_le_one k hx)

theorem collisionHit_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < collisionHit k x := by
  have he := expPartial_le_exp (k + 1) hx.le
  rw [expPartial_succ] at he
  have ht : 0 < x ^ k / (k.factorial : ℝ) := by positivity
  have hlt : expPartial k x < Real.exp x := by linarith
  have hp := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-x))
  have hm : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [hm] at hp
  exact sub_pos.mpr hp

theorem collisionHit_le_one (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    collisionHit k x ≤ 1 := sub_le_self _ (collisionPhi_pos k hk hx).le

theorem collisionHit_mono (k : ℕ) (hk : 0 < k) : MonotoneOn (collisionHit k) (Ici 0) := by
  have hm : MonotoneOn (collisionLog k) (Ici 0) := by
    cases k with
    | zero => omega
    | succ n =>
      apply monotoneOn_nonneg_of_hasDerivAt (fun x hx => hasDerivAt_collisionLog_succ n hx)
      intro x hx
      exact div_nonneg (div_nonneg (pow_nonneg hx n) (by positivity))
        (expPartial_pos (n + 1) (by omega) hx).le
  intro x hx y hy hxy
  apply sub_le_sub_left
  rw [collisionPhi_eq_exp_neg_log k hk hx, collisionPhi_eq_exp_neg_log k hk hy]
  exact Real.exp_le_exp.mpr (neg_le_neg (hm hx hy hxy))

theorem ofReal_collisionHit (k : ℕ) (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (collisionHit k x) = 1 - ENNReal.ofReal (collisionPhi k x) := by
  rw [collisionHit, ENNReal.ofReal_sub 1 (collisionPhi_pos k hk hx).le, ENNReal.ofReal_one]

def pairContractionDelta (k : ℕ) : ℝ :=
  min (collisionHit k k * Real.exp (-(k : ℝ) / (2 * pairScaleFactor k)))
    (collisionHit k (1 / 4) * Real.exp (-1 - 1 / (k.factorial : ℝ)))

def pairContractionRho (k : ℕ) : ℝ := 1 - pairContractionDelta k

theorem pairContractionDelta_pos {k : ℕ} (hk : 0 < k) : 0 < pairContractionDelta k := by
  apply lt_min
  · exact mul_pos (collisionHit_pos k (by exact_mod_cast hk)) (Real.exp_pos _)
  · exact mul_pos (collisionHit_pos k (by norm_num)) (Real.exp_pos _)

theorem pairContractionDelta_le_one {k : ℕ} (hk : 0 < k) : pairContractionDelta k ≤ 1 := by
  apply le_trans (min_le_right _ _)
  have he : Real.exp (-1 - 1 / (k.factorial : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have h : 0 ≤ 1 / (k.factorial : ℝ) := by positivity
      linarith)
  exact mul_le_one₀ (collisionHit_le_one k hk (by norm_num)) (Real.exp_pos _).le he

theorem pairContractionRho_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ pairContractionRho k :=
  sub_nonneg.mpr (pairContractionDelta_le_one hk)

theorem pairContractionRho_lt_one {k : ℕ} (hk : 0 < k) : pairContractionRho k < 1 :=
  sub_lt_self _ (pairContractionDelta_pos hk)

variable {α : Type*} [DecidableEq α] [Countable α]
variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem pair_merge_lower_small (p : PMF α) {k : ℕ} (hk : 0 < k) (x z : α) (hxz : x ≠ z)
    (hsmall : mass p x + mass p z ≤ collisionScale p k / 2) :
    ENNReal.ofReal (collisionHit k k * Real.exp (-(k : ℝ) / (2 * pairScaleFactor k))) ≤
      (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z} := by
  let a := collisionScale p k
  let b := outsideCollisionScale p k x z
  let d := pairScaleFactor k
  have ha : 0 < a := collisionScale_pos p hk
  have hb : 0 < b := outsideCollisionScale_pos_of_small_pair p hk x z hxz hsmall
  have hd : 0 < d := pairScaleFactor_pos hk
  let t : ℝ≥0 := ⟨(k : ℝ) / b, div_nonneg (Nat.cast_nonneg k) hb.le⟩
  have hbt : b * t = (k : ℝ) := by change b * ((k : ℝ) / b) = _; field_simp
  have hout := outside_noCollision_small_pair_upper p hk x z hxz hsmall t
  change poissonCountsLaw (fun a : outsidePair x z => sourceRates p a) t (poissonNoCollision k) ≤
    ENNReal.ofReal (collisionPhi k (b * t)) at hout
  rw [hbt] at hout
  have htail : ENNReal.ofReal (collisionHit k k) ≤
      1 - poissonCountsLaw (fun a : outsidePair x z => sourceRates p a) t (poissonNoCollision k) := by
    rw [ofReal_collisionHit k hk (Nat.cast_nonneg k)]
    exact tsub_le_tsub_left hout 1
  have hratio : (mass p x + mass p z) / b ≤ 1 / (2 * d) := by
    apply (div_le_div_iff₀ hb (by positivity)).mpr
    calc
      (mass p x + mass p z) * (2 * d) ≤ (a / 2) * (2 * d) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = a * d := by ring
      _ ≤ 1 * b := by simpa [a, b, d] using outsideCollisionScale_small_pair p hk x z hxz hsmall
  have ht : (mass p x + mass p z) * t ≤ (k : ℝ) / (2 * d) := by
    have h := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg k)
    change (mass p x + mass p z) * ((k : ℝ) / b) ≤ _
    calc
      (mass p x + mass p z) * ((k : ℝ) / b) = (k : ℝ) * ((mass p x + mass p z) / b) := by ring
      _ ≤ (k : ℝ) * (1 / (2 * d)) := h
      _ = (k : ℝ) / (2 * d) := by ring
  have hzero : ENNReal.ofReal (Real.exp (-(k : ℝ) / (2 * d))) ≤
      ENNReal.ofReal (Real.exp (-((mass p x + mass p z) * t))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg ht
  apply le_trans _ (pairAbsentCollision_probability_le_merge p hk t x z)
  rw [pairAbsentCollision_probability (sourceRates p) t hk x z hxz]
  change ENNReal.ofReal (collisionHit k k * Real.exp (-(k : ℝ) / (2 * d))) ≤
    ENNReal.ofReal (Real.exp (-((mass p x + mass p z) * t))) *
      (1 - poissonCountsLaw (fun a : outsidePair x z => sourceRates p a) t (poissonNoCollision k))
  rw [ENNReal.ofReal_mul (collisionHit_nonneg k (Nat.cast_nonneg k)), mul_comm]
  exact mul_le_mul' hzero htail

theorem pair_merge_lower_large (p : PMF α) {k : ℕ} (hk : 0 < k) (x z : α) (hxz : x ≠ z)
    (hlarge : collisionScale p k / 4 < mass p x) :
    ENNReal.ofReal (collisionHit k (1 / 4) * Real.exp (-1 - 1 / (k.factorial : ℝ))) ≤
      (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z} := by
  let a := collisionScale p k
  have ha : 0 < a := collisionScale_pos p hk
  let t : ℝ≥0 := ⟨1 / a, by positivity⟩
  have hat : a * t = 1 := by change a * (1 / a) = 1; field_simp
  have harg : (1 / 4 : ℝ) ≤ mass p x * t := by
    change (1 / 4 : ℝ) ≤ mass p x * (1 / a)
    rw [mul_one_div]
    apply (le_div_iff₀ ha).mpr
    change a / 4 < mass p x at hlarge
    linarith
  have hhit : ENNReal.ofReal (collisionHit k (1 / 4)) ≤
      1 - ENNReal.ofReal (collisionPhi k (mass p x * t)) := by
    rw [← ofReal_collisionHit k hk (mul_nonneg (mass_nonneg p x) t.coe_nonneg)]
    exact ENNReal.ofReal_le_ofReal (collisionHit_mono k hk (by norm_num)
      (mul_nonneg (mass_nonneg p x) t.coe_nonneg) harg)
  have hz : mass p z * t ≤ 1 := by
    calc
      mass p z * t ≤ a * t := mul_le_mul_of_nonneg_right (mass_le_collisionScale p hk z) t.coe_nonneg
      _ = 1 := hat
  have hzero : ENNReal.ofReal (Real.exp (-1)) ≤
      ENNReal.ofReal (Real.exp (-(mass p z * t))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hz))
  have hout := outside_noCollision_lower p hk x z hxz t
  change ENNReal.ofReal (Real.exp (-((a * t) ^ k / (k.factorial : ℝ)))) ≤ _ at hout
  rw [hat, one_pow] at hout
  have hprod := mul_le_mul' (mul_le_mul' hhit hzero) hout
  have hcoef : ENNReal.ofReal (collisionHit k (1 / 4)) * ENNReal.ofReal (Real.exp (-1)) *
      ENNReal.ofReal (Real.exp (-(1 / (k.factorial : ℝ)))) =
      ENNReal.ofReal (collisionHit k (1 / 4) * Real.exp (-1 - 1 / (k.factorial : ℝ))) := by
    rw [← ENNReal.ofReal_mul (collisionHit_nonneg k (by norm_num)),
      ← ENNReal.ofReal_mul (mul_nonneg (collisionHit_nonneg k (by norm_num)) (Real.exp_pos _).le)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    rfl
  rw [hcoef] at hprod
  apply le_trans _ (pairWinnerCollision_probability_le_merge p hk t x z)
  rw [pairWinnerCollision_probability (sourceRates p) t k x z hxz]
  exact hprod

theorem block_pair_merge_lower (p : PMF α) {k : ℕ} (hk : 0 < k) (x z : α) (hxz : x ≠ z) :
    ENNReal.ofReal (pairContractionDelta k) ≤
      (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z} := by
  by_cases hsmall : mass p x + mass p z ≤ collisionScale p k / 2
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      (pair_merge_lower_small p hk x z hxz hsmall)
  · have hlarge : collisionScale p k / 4 < mass p x ∨ collisionScale p k / 4 < mass p z := by
      push_neg at hsmall
      rcases lt_or_ge (collisionScale p k / 4) (mass p x) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    apply le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    rcases hlarge with hx | hz
    · exact pair_merge_lower_large p hk x z hxz hx
    · simpa only [eq_comm] using pair_merge_lower_large p hk z x hxz.symm hz

theorem block_pair_separation_le (p : PMF α) {k : ℕ} (hk : 0 < k) (x z : α) (hxz : x ≠ z) :
    (collisionBlockLaw p k hk).toMeasure {B | B.toCollisionMap.eval x ≠ B.toCollisionMap.eval z} ≤
      ENNReal.ofReal (pairContractionRho k) := by
  let C : Set (CollisionBlock α k) := {B | B.toCollisionMap.eval x = B.toCollisionMap.eval z}
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  change (collisionBlockLaw p k hk).toMeasure Cᶜ ≤ _
  rw [measure_compl hC (measure_ne_top _ _), measure_univ, pairContractionRho,
    ENNReal.ofReal_sub 1 (pairContractionDelta_pos hk).le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (block_pair_merge_lower p hk x z hxz) 1

theorem blockImage_uniform_excess_mean_le (p : PMF α) {k : ℕ} (hk : 0 < k)
    (S : Finset α) (hS : S.Nonempty) :
    (∫⁻ B : CollisionBlock α k, (((S.image B.toCollisionMap.eval).card - 1 : ℕ) : ℝ≥0∞)
      ∂(collisionBlockLaw p k hk).toMeasure) ≤
        ENNReal.ofReal (pairContractionRho k) * ((S.card - 1 : ℕ) : ℝ≥0∞) :=
  blockImage_excess_mean_le p hk (ENNReal.ofReal (pairContractionRho k))
    (fun x z hxz => block_pair_separation_le p hk x z hxz) S hS

end ProbabilityPowering

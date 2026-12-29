import ProbabilityPowering.BinaryWalkFormula

set_option autoImplicit false

/-! # Deterministic boundary inputs and the actual returned label -/

noncomputable section
namespace ProbabilityPowering
open MeasureTheory Set Filter
open scoped Classical ENNReal

def binaryWalkOutput (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2) : Fin 2 :=
  if ω ∈ ⋃ n, binaryWalkUpperEvent L i n then 0 else 1

theorem measurable_binaryWalkOutput (L : ℕ) (i : Fin (L + 1)) :
    Measurable (binaryWalkOutput L i) :=
  Measurable.ite (MeasurableSet.iUnion (measurableSet_binaryWalkUpperEvent L i))
    measurable_const measurable_const

theorem binaryWalkOutput_of_upper (L : ℕ) (i : Fin (L + 1)) (ω : ℕ → Fin 2)
    (n : ℕ) (hn : binaryWalkPosition L i ω n = Fin.last L) : binaryWalkOutput L i ω = 0 := by
  apply if_pos
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

theorem binaryWalkOutput_of_lower (L : ℕ) (hL : 0 < L) (i : Fin (L + 1)) (ω : ℕ → Fin 2)
    (n : ℕ) (hn : (binaryWalkPosition L i ω n).val = 0) : binaryWalkOutput L i ω = 1 := by
  apply if_neg
  intro h
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
  have hb : binaryWalkBoundary L (binaryWalkPosition L i ω n) := Or.inl hn
  have hu : binaryWalkBoundary L (binaryWalkPosition L i ω m) := by
    rw [hm]; exact Or.inr rfl
  have he := (binaryWalkPosition_absorbing L i ω (Nat.le_max_left n m) hb).symm.trans
    (binaryWalkPosition_absorbing L i ω (Nat.le_max_right n m) hu)
  have hv := congrArg Fin.val he
  rw [hn, hm] at hv
  simp only [Fin.val_last] at hv
  omega

theorem binaryWalkOutput_correct_at_time (L : ℕ) (hL : 0 < L) (i : Fin (L + 1))
    (ω : ℕ → Fin 2) (n : ℕ) (ht : binaryWalkTime L i ω = (n : ℕ)) :
    (binaryWalkOutput L i ω = 0 ∧ (binaryWalkPosition L i ω n).val = L) ∨
      (binaryWalkOutput L i ω = 1 ∧ (binaryWalkPosition L i ω n).val = 0) := by
  have hb := (binaryWalkTime_le_iff L i ω n).mp (le_of_eq ht)
  rcases hb with hb | hb
  · exact Or.inr ⟨binaryWalkOutput_of_lower L hL i ω n hb, hb⟩
  · exact Or.inl ⟨binaryWalkOutput_of_upper L i ω n (Fin.ext hb), hb⟩

theorem binaryWalkOutput_multiplicity (k : ℕ) (hk : 0 < k) (ω : ℕ → Fin 2) (n : ℕ)
    (ht : binaryWalkTime (2 * k) ⟨k, by omega⟩ ω = (n : ℕ)) :
    k ≤ (samples ω n).count (binaryWalkOutput (2 * k) ⟨k, by omega⟩ ω) := by
  have h := binaryWalk_returned_multiplicity k (samples ω n)
  rcases binaryWalkOutput_correct_at_time (2 * k) (by omega) ⟨k, by omega⟩ ω n ht
    with ⟨hout, hpos⟩ | ⟨hout, hpos⟩
  · rw [hout]; exact h.1 hpos
  · rw [hout]; exact h.2 hpos

theorem binaryWalkPosition_all_up (k : ℕ) (hk : 0 < k) (ω : ℕ → Fin 2)
    (hω : ∀ n, ω n = 0) (n : ℕ) (hn : n ≤ k) :
    (binaryWalkPosition (2 * k) ⟨k, by omega⟩ ω n).val = k + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := ih (by omega)
    have hb : ¬ binaryWalkBoundary (2 * k) (binaryWalkPosition (2 * k) ⟨k, by omega⟩ ω n) := by
      simp only [binaryWalkBoundary, hv]; omega
    rw [binaryWalkPosition_succ, hω n, binaryWalkStep_up _ _ hb, hv]
    omega

theorem binaryWalkPosition_all_down (k : ℕ) (hk : 0 < k) (ω : ℕ → Fin 2)
    (hω : ∀ n, ω n = 1) (n : ℕ) (hn : n ≤ k) :
    (binaryWalkPosition (2 * k) ⟨k, by omega⟩ ω n).val = k - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := ih (by omega)
    have hb : ¬ binaryWalkBoundary (2 * k) (binaryWalkPosition (2 * k) ⟨k, by omega⟩ ω n) := by
      simp only [binaryWalkBoundary, hv]; omega
    rw [binaryWalkPosition_succ, hω n, binaryWalkStep_down _ _ hb, hv]
    omega

theorem binaryWalk_all_up (k : ℕ) (hk : 0 < k) (ω : ℕ → Fin 2) (hω : ∀ n, ω n = 0) :
    binaryWalkTime (2 * k) ⟨k, by omega⟩ ω = (k : ℕ) ∧
      binaryWalkOutput (2 * k) ⟨k, by omega⟩ ω = 0 := by
  have hend : (binaryWalkPosition (2 * k) ⟨k, by omega⟩ ω k).val = 2 * k := by
    rw [binaryWalkPosition_all_up k hk ω hω k le_rfl]; omega
  refine ⟨?_, binaryWalkOutput_of_upper _ _ ω k (Fin.ext hend)⟩
  apply le_antisymm ((binaryWalkTime_le_iff _ _ ω k).mpr (Or.inr hend))
  cases ht : binaryWalkTime (2 * k) ⟨k, by omega⟩ ω with
  | top => exact le_top
  | coe m =>
    have hm := (binaryWalkTime_le_iff (2 * k) ⟨k, by omega⟩ ω m).mp (le_of_eq ht)
    by_contra hnot
    have hmk : m < k := WithTop.coe_lt_coe.mp (lt_of_not_ge hnot)
    have hv := binaryWalkPosition_all_up k hk ω hω m hmk.le
    simp only [binaryWalkBoundary, hv] at hm
    omega

theorem binaryWalk_all_down (k : ℕ) (hk : 0 < k) (ω : ℕ → Fin 2) (hω : ∀ n, ω n = 1) :
    binaryWalkTime (2 * k) ⟨k, by omega⟩ ω = (k : ℕ) ∧
      binaryWalkOutput (2 * k) ⟨k, by omega⟩ ω = 1 := by
  have hend : (binaryWalkPosition (2 * k) ⟨k, by omega⟩ ω k).val = 0 := by
    rw [binaryWalkPosition_all_down k hk ω hω k le_rfl]; omega
  refine ⟨?_, binaryWalkOutput_of_lower _ (by omega) _ ω k hend⟩
  apply le_antisymm ((binaryWalkTime_le_iff _ _ ω k).mpr (Or.inl hend))
  cases ht : binaryWalkTime (2 * k) ⟨k, by omega⟩ ω with
  | top => exact le_top
  | coe m =>
    have hm := (binaryWalkTime_le_iff (2 * k) ⟨k, by omega⟩ ω m).mp (le_of_eq ht)
    by_contra hnot
    have hmk : m < k := WithTop.coe_lt_coe.mp (lt_of_not_ge hnot)
    have hv := binaryWalkPosition_all_down k hk ω hω m hmk.le
    simp only [binaryWalkBoundary, hv] at hm
    omega

theorem iidStream_binaryWalk_zero_input (p : PMF (Fin 2)) (hp : p 0 = 0)
    (k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, binaryWalkTime (2 * k) ⟨k, by omega⟩ ω = (k : ℕ) ∧
      binaryWalkOutput (2 * k) ⟨k, by omega⟩ ω = 1 := by
  filter_upwards [iidStream_ae_mem_support p] with ω hω
  apply binaryWalk_all_down k hk ω
  intro n
  have hn := hω n
  have hne : ω n ≠ 0 := by intro he; apply hn; simpa [he] using hp
  omega

theorem iidStream_binaryWalk_one_input (p : PMF (Fin 2)) (hp : p 1 = 0)
    (k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂iidStream p, binaryWalkTime (2 * k) ⟨k, by omega⟩ ω = (k : ℕ) ∧
      binaryWalkOutput (2 * k) ⟨k, by omega⟩ ω = 0 := by
  filter_upwards [iidStream_ae_mem_support p] with ω hω
  apply binaryWalk_all_up k hk ω
  intro n
  have hn := hω n
  have hne : ω n ≠ 1 := by intro he; apply hn; simpa [he] using hp
  omega

end ProbabilityPowering

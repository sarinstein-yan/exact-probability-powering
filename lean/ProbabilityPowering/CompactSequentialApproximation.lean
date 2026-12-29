import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false

/-! # Uniform approximation on compact sets of changing finite grids

This criterion permits the admissible grid and its probability kernel to
change with the population. Convergence along every convergent grid sequence
implies a uniform approximation on each compact set.
-/

noncomputable section
namespace ProbabilityPowering
open Set Filter
open scoped Topology Classical

theorem compact_grid_uniform_of_sequential
    {X δ : Type*} [MetricSpace X]
    (K : Set X) (hK : IsCompact K) (valid : ℕ → δ → Prop)
    (A : ℕ → δ → X) (q : ℕ → δ → ℝ) (g : X → ℝ) (hg : Continuous g)
    (hlim : ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ (d : ℕ → δ),
      (∀ n, valid (N n) (d n)) → ∀ x ∈ K,
      Tendsto (fun n => A (N n) (d n)) atTop (𝓝 x) →
      Tendsto (fun n => q (N n) (d n)) atTop (𝓝 (g x)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d, valid n d → A n d ∈ K → dist (q n d) (g (A n d)) < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  choose N hN d hv hmem hbad using h
  have hNt : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (hN n)
  obtain ⟨x, hx, φ, hφ, hAx⟩ := hK.tendsto_subseq hmem
  have hq := hlim (N ∘ φ) (hNt.comp hφ.tendsto_atTop) (d ∘ φ)
    (fun n => hv (φ n)) x hx hAx
  have hgA := hg.continuousAt.tendsto.comp hAx
  have hd := hq.dist hgA
  rw [dist_self] at hd
  obtain ⟨n, hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hbad (φ n))) hn

end ProbabilityPowering

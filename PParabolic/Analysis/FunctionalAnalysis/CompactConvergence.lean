/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compact convergence for pointwise convergent contractive operator families. -/

public section

open Filter
open scoped Topology

namespace PParabolic.Analysis

/-- If a sequence of contractions converges pointwise to the identity on a compact set, it converges uniformly there.
This is the operator form of the finite-net step. -/
theorem exists_index_uniform_error_lt_of_pointwise_of_opNorm_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K)
    (T : ℕ → E →L[ℝ] E)
    (hT : ∀ k, ‖T k‖ ≤ 1)
    (hpoint : ∀ x ∈ K, Tendsto (fun k => ‖T k x - x‖) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ K, ‖T k x - x‖ < ε := by
  let F : ℕ → E → ℝ := fun k x => ‖T k x - x‖
  have hLip (k : ℕ) : LipschitzOnWith 2 (F k) K := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq]
    calc
      |‖T k x - x‖ - ‖T k y - y‖| ≤ ‖(T k x - x) - (T k y - y)‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖T k (x - y) - (x - y)‖ := by congr 1; rw [map_sub]; abel
      _ ≤ ‖T k (x - y)‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ 2 * dist x y := by
        have hmap : ‖T k (x - y)‖ ≤ ‖x - y‖ := by
          calc
            ‖T k (x - y)‖ ≤ ‖T k‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm (T k) _
            _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (hT k) (norm_nonneg _)
            _ = ‖x - y‖ := one_mul _
        rw [dist_eq_norm]
        linarith
  let G : ℕ → K → ℝ := fun k x => F k x
  have hGLip (k : ℕ) : LipschitzWith 2 (G k) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (F k x.1) (F k y.1) ≤ 2 * dist x.1 y.1
    exact LipschitzOnWith.dist_le_mul (hLip k) x.1 x.2 y.1 y.2
  have hGLipOn (k : ℕ) : LipschitzOnWith 2 (G k) (Set.univ : Set K) :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ => (hGLip k).dist_le_mul x y
  have hGeq : EquicontinuousOn G (Set.univ : Set K) :=
    (LipschitzOnWith.uniformEquicontinuousOn G 2 hGLipOn).equicontinuousOn
  let 𝔖 : Set (Set K) := {Set.univ}
  set_option linter.style.haveILetI false in
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hUniv : IsCompact (Set.univ : Set K) := isCompact_univ
  have h𝔖compact : ∀ C ∈ 𝔖, IsCompact C := by
    intro C hC
    have hC' : C = (Set.univ : Set K) := by simpa [𝔖] using hC
    rw [hC']
    exact hUniv
  have h𝔖eq : ∀ C ∈ 𝔖, EquicontinuousOn G C := by
    intro C hC
    have hC' : C = (Set.univ : Set K) := by simpa [𝔖] using hC
    rw [hC']
    exact hGeq
  have h𝔖covers : ⋃₀ 𝔖 = Set.univ := by simp [𝔖]
  have hpoint' : Tendsto G atTop (𝓝 (fun _ : K => (0 : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro x
    exact hpoint x.1 x.2
  have hunif : Tendsto (UniformOnFun.ofFun 𝔖 ∘ G) atTop
      (𝓝 (UniformOnFun.ofFun 𝔖 (fun _ : K => (0 : ℝ)))) :=
    (EquicontinuousOn.tendsto_uniformOnFun_iff_pi h𝔖compact h𝔖covers h𝔖eq atTop
      (fun _ : K => (0 : ℝ))).2 hpoint'
  have hunif_univ : TendstoUniformlyOn G (fun _ : K => (0 : ℝ)) atTop
      (Set.univ : Set K) := by
    have h := (UniformOnFun.tendsto_iff_tendstoUniformlyOn).1 hunif
    have h' := h Set.univ (by simp [𝔖])
    change TendstoUniformlyOn G (fun _ : K => (0 : ℝ)) atTop (Set.univ : Set K) at h'
    exact h'
  rw [Metric.tendstoUniformlyOn_iff] at hunif_univ
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hunif_univ ε hε)
  refine ⟨k₀, fun k hk x hx => ?_⟩
  have hx' := hk₀ k hk ⟨x, hx⟩ (Set.mem_univ _)
  simpa [G, F] using hx'

end PParabolic.Analysis

end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open Filter
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c26_cauchySeq_of_power_control
    {α : Type*} [MetricSpace α] [CompleteSpace α]
    (f : ℕ → α) (err : ℕ × ℕ → ℝ) (r : ℝ)
    (hr : 0 < r) (herr_nonneg : ∀ ij, 0 ≤ err ij)
    (herr : Tendsto err (atTop ×ˢ atTop) (𝓝 0))
    (hstable : ∀ ij, dist (f ij.1) (f ij.2) ^ r ≤ err ij) :
    CauchySeq f ∧ ∃ u, Tendsto f atTop (𝓝 u) := by
  have hdistEvent (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ ij : ℕ × ℕ in atTop ×ˢ atTop, dist (f ij.1) (f ij.2) < ε := by
    have hεpow : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
    filter_upwards [Metric.tendsto_nhds.mp herr (ε ^ r) hεpow] with ij hsmall
    have hsmall' : err ij < ε ^ r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nonneg ij)] at hsmall
      exact hsmall
    by_contra hnot
    have hεle : ε ≤ dist (f ij.1) (f ij.2) := le_of_not_gt hnot
    have hpow : ε ^ r ≤ dist (f ij.1) (f ij.2) ^ r :=
      Real.rpow_le_rpow hε.le hεle hr.le
    exact (not_lt_of_ge (hpow.trans (hstable ij))) hsmall'
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨pa, hpa, pb, hpb, hp⟩ :=
      Filter.eventually_prod_iff.mp (hdistEvent ε hε)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpa
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hpb
    refine ⟨max N M, ?_⟩
    intro j hj k hk
    apply hp
    · exact hN j (le_trans (le_max_left N M) hj)
    · exact hM k (le_trans (le_max_right N M) hk)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨hcauchy, ⟨u, hu⟩⟩

/-- Two pairwise power estimates controlled by the same vanishing numerical
error give Cauchy convergence and actual limits in both complete metric spaces. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_pair_cauchy_limits_of_vanishing_error
    {α β : Type*} [MetricSpace α] [CompleteSpace α]
      [MetricSpace β] [CompleteSpace β]
    (u : ℕ → α) (v : ℕ → β) (err : ℕ × ℕ → ℝ)
    (ru rv : ℝ) (hru : 0 < ru) (hrv : 0 < rv)
    (herr_nonneg : ∀ ij, 0 ≤ err ij)
    (herr : Tendsto err (atTop ×ˢ atTop) (𝓝 0))
    (hu_stable : ∀ ij, dist (u ij.1) (u ij.2) ^ ru ≤ err ij)
    (hv_stable : ∀ ij, dist (v ij.1) (v ij.2) ^ rv ≤ err ij) :
    CauchySeq u ∧ CauchySeq v ∧
      (∃ uLimit, Tendsto u atTop (𝓝 uLimit)) ∧
      (∃ vLimit, Tendsto v atTop (𝓝 vLimit)) := by
  have hu := Wiener.Resolutivity.Obstacle.c26_cauchySeq_of_power_control u err ru hru herr_nonneg herr hu_stable
  have hv := Wiener.Resolutivity.Obstacle.c26_cauchySeq_of_power_control v err rv hrv herr_nonneg herr hv_stable
  exact ⟨hu.1, hv.1, hu.2, hv.2⟩

end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.RegularizedFluxLimits
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Wiener
open scoped ENNReal Topology

private theorem c29_c27_convergence {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (a z : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (a0 z0 : Lp (PParabolic.HilbertVec n) p.q μ)
    (ha : Tendsto a atTop (𝓝 a0)) (hz : Tendsto z atTop (𝓝 z0)) :
    Tendsto (fun k => PParabolic.Obstacle.Internal.shiftedFluxLp p (a k) (z k)) atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0)) :=
  (PParabolic.Obstacle.Internal.strong_flux_C27_step2 p hn a z a0 z0 ha hz).2

/-- Strong shifted-flux convergence for varying backgrounds and gradients,
together with the regularization error bound. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_varying_flux_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}
    (p : PParabolic.Exponent) (hp : p.val ≤ 2) (hn : 1 ≤ n)
    (a z : ℕ → Lp (PParabolic.HilbertVec n) p.q μ) (a0 z0 : Lp (PParabolic.HilbertVec n) p.q μ)
    (ha : Tendsto a atTop (𝓝 a0)) (hz : Tendsto z atTop (𝓝 z0))
    (δ : ℕ → NNReal) (hδ : Tendsto δ atTop (𝓝 0))
    (Fδ : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hFδ : ∀ i, Fδ i =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (δ i) (fun x => a i x) y (z i y)) :
    (∀ i, ‖Fδ i - PParabolic.Obstacle.Internal.shiftedFluxLp p (a i) (z i)‖ ≤
      2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ i : ℝ) ^ (p.val - 1)) ∧
    Tendsto Fδ atTop (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0)) := by
  have hbound (i : ℕ) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_regularized_shifted_flux_error p hp hn
    (a i) (z i) (δ i) (Fδ i) (hFδ i)).2
  have hzero : Tendsto (fun i => PParabolic.Obstacle.Internal.shiftedFluxLp p (a i) (z i)) atTop
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0)) := Wiener.Resolutivity.Obstacle.c29_c27_convergence p hn a z a0 z0 ha hz
  have hδreal : Tendsto (fun i => (δ i : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hδ
  have hpow := hδreal.rpow_const (Or.inr (sub_pos.mpr p.one_lt).le)
  have hsmall : Tendsto (fun i =>
      2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ i : ℝ) ^ (p.val - 1)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr p.one_lt).ne', mul_zero] using
      hpow.const_mul (2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate))
  refine ⟨hbound, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε1 := hsmall.eventually_lt_const (half_pos hε)
  have hε2 := hzero.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hε1, hε2] with i hi1 hi2
  have hi2' : dist (PParabolic.Obstacle.Internal.shiftedFluxLp p (a i) (z i)) (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0) < ε/2 := hi2
  calc
    dist (Fδ i) (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0) ≤
      dist (Fδ i) (PParabolic.Obstacle.Internal.shiftedFluxLp p (a i) (z i)) +
        dist (PParabolic.Obstacle.Internal.shiftedFluxLp p (a i) (z i)) (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0) := dist_triangle _ _ _
    _ ≤ 2 * (2 : ℝ) ^ (2 - p.val) * μ.real Set.univ ^ (1 / p.conjugate) *
        (δ i : ℝ) ^ (p.val - 1) + dist (PParabolic.Obstacle.Internal.shiftedFluxLp p (a i) (z i)) (PParabolic.Obstacle.Internal.shiftedFluxLp p a0 z0) :=
      add_le_add (by simpa only [dist_eq_norm] using hbound i) (le_refl _)
    _ < ε := by linarith only [hi1, hi2']

end Wiener.Resolutivity.Obstacle
end

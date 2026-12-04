/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.TimeFluxSupport
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14FluxSignModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

private theorem c14Source_pointwise_mono {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (a z w : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a) () z -
        PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => a) () w) (z-w) := by
  have hs : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have h := d.delta_range
    rw [if_pos hp] at h
    exact h.1
  have hd : 2 < p.val → d.delta = 0 := by
    intro hp
    have h := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at h
    exact h
  by_cases h : z = w
  · subst w
    simp
  · exact (PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta hs hd a z w h).le

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_source_flux_nonnegative {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (gradSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (grad : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hXi : ∀ k, xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradSeq k y))
    (hFlux : xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y)) :
    ∀ k, 0 ≤ ∫ y, inner ℝ (xiSeq k y-xi y)
      (gradSeq k y-grad y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  intro k
  apply integral_nonneg_of_ae
  filter_upwards [hXi k, hFlux] with y hk h
  have hm := Wiener.Resolutivity.Obstacle.c14Source_pointwise_mono d (d.aExtension y) (gradSeq k y) (grad y)
  have hm' : 0 ≤ inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (gradSeq k y) -
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (grad y))
      (gradSeq k y-grad y) := by
    simpa only [PParabolic.Existence.Internal.shiftedFlux] using hm
  exact hm'.trans_eq (congrArg₂
    (fun a b : PParabolic.HilbertVec n => inner ℝ (a-b) (gradSeq k y-grad y)) hk.symm h.symm)

end Wiener.Resolutivity.Obstacle
end

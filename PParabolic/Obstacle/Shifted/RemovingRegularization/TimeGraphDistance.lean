/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.Obstacle.Shifted.RemovingRegularization.TimeGraphBound
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219bBaseModule

private def C24SpatialGraphEstimate {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (A : ℝ) : Prop :=
  ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
    ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖

private def C24JointGraphEstimate {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d) (A : ℝ) : Prop :=
  ∀ u : d.X, ‖u‖ ≤ A * ‖G u‖ + ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) u‖

private theorem c24_joint_graph_estimate {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G)
    (A : ℝ) (hA : 0 ≤ A) (hpoint : C24SpatialGraphEstimate d A) :
    C24JointGraphEstimate d G A := by
  intro u
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_time_graph_norm_bound d A hA hpoint u (G u) (sections.holds u)

/-- Poincare controls source-X differences through the same joint map. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_joint_graph_distance_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d G)
    (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ v : d.V, ‖v‖ ≤ A * ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ +
      ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖)
    (u v : d.X) :
    ‖u-v‖ ≤ A * ‖G u-G v‖ +
      ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (u-v)‖ := by
  have hbound : Wiener.Resolutivity.Obstacle.C24JointGraphEstimate d G A :=
    Wiener.Resolutivity.Obstacle.c24_joint_graph_estimate d G sections A hA hpoint
  have h : ‖u-v‖ ≤ A * ‖G (u-v)‖ + ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (u-v)‖ := hbound (u-v)
  have hsub : G (u-v) = G u-G v := G.map_sub u v
  exact h.trans_eq (congrArg
    (fun g : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =>
      A * ‖g‖ + ‖(PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T) (u-v)‖) hsub)

end Wiener.Resolutivity.Obstacle
end

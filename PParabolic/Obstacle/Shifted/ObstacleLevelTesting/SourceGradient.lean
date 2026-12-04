/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ObstacleGradient
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.JointGradient
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceGradientCombination
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.JointLevelValue
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9SourceGradientModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- The fixed obstacle and level test have the source joint gradient mask. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_gradient {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (uψ u v : d.X) (Hψ : ℝ → d.H)
    (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (epsilon : ℝ)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0)
    (hg : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.snd x = if epsilon < ((uψ-u).val t).val.snd x then
        ((uψ-u).val t).val.fst.val.snd x else 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, J v y =
      if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0 := by
  have hvalue := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_level_value d P hP (uψ-u) v epsilon hv
  have hgrad := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_level_gradient d P hP J hJ (uψ-u) v epsilon hg
  have hobs := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_obstacle_gradient d P hP J hJ uψ Hψ gψ Gψ hC3
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_joint_source_gradient d P J uψ u v epsilon hvalue hgrad hobs
end Wiener.Resolutivity.Obstacle
end

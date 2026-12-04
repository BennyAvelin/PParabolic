/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ResidualFromIBP
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ObstacleCylinderIntegrationByParts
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ResidualIdentityModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- The source residual identity for the fixed localized test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_residual_identity {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar)
    (hC3 : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ)
    (v w : d.X) (t : ℝ) (ht : t ≤ d.T)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0)
 :
    (∫ s, Gψ s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in d.D ×ˢ Ioo 0 t,
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)) (J v y)) =
      ∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y + d.q y) * P v y := by
  have hspatial := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_spatial_cylinder_ibp d P hP J hJ v t ht
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_residual_identity_of_spatial_ibp d P hP J uψ Hψ gψ Gψ hC3 v w t ht hcut hspatial
end Wiener.Resolutivity.Obstacle
end

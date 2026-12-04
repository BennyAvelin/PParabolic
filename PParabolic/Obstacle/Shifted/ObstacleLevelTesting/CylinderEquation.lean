/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LocalizedEquation
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.CylinderMeasure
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9CylinderEqModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem transportIntegral {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (h : μ = ν) (a : ℝ) (f g : α → ℝ)
    (he : a + ∫ y, f y ∂μ = ∫ y, g y ∂μ) :
    a + ∫ y, f y ∂ν = ∫ y, g y ∂ν := by
  rw [← h]
  exact he
/-- The weak equation on the initial cylinder for its localized test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_cylinder_penalized_equation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (u : d.X) (du : d.XStar) (epsilon : ℝ)
    (hC7 : ∀ w : d.X,
      (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y) * P w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    (v w : d.X) (t : ℝ) (ht : t ≤ d.T)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0) :
    (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y in (d.D ×ˢ Ioo 0 t),
        (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y) * P v y) ∂volume) =
    ∫ y in (d.D ×ˢ Ioo 0 t), d.q y * P v y ∂volume := by
  have heq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_penalized_equation d P hP J hJ u du epsilon hC7 v w t hcut
  have hm := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_initial_cylinder_measure d t ht
  exact @Wiener.Resolutivity.Obstacle.transportIntegral (PParabolic.Space n × ℝ) _
    ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict {y | y.2 ∈ Ioo 0 t})
    (volume.restrict (d.D ×ˢ Ioo 0 t)) hm
    (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J v y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P u y - d.psiExtension y) * P v y)
    (fun y => d.q y * P v y) heq
end Wiener.Resolutivity.Obstacle
end

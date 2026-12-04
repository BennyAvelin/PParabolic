/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LocalizedProduct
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9LocalizedSourceModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- Both joint source fields restrict with the fixed time-localized test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_source_fields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (v w : d.X) (t : ℝ)
    (hcut : ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Ioo 0 t then v.val s else 0) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P w y = if y.2 ∈ Ioo 0 t then P v y else 0) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      J w y = if y.2 ∈ Ioo 0 t then J v y else 0) := by
  have hv := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_joint_field d (fun z => P z)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) hP v w t hcut
  have hg := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_joint_field d (fun z => J z)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d) hJ v w t hcut
  exact ⟨hv,hg⟩
end Wiener.Resolutivity.Obstacle
end

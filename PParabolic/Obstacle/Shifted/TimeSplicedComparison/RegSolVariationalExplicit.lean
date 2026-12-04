/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
@[expose] public section
open MeasureTheory Filter Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c21_regsol_variational_explicit {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (s : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d) (v : d.X)
    (hv : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      d.psiExtension y ≤ s.base.maps.P v y) :
    (∫ t, s.base.objects.derivative t
      ((v - s.base.objects.w).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (s.base.maps.G s.base.objects.w y))
        (s.base.maps.G (v - s.base.objects.w) y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
      ∫ y, d.q y * s.base.maps.P
        (v - s.base.objects.w) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have h := s.c15.variational.holds v hv
  change 0 ≤
    (∫ t, s.base.objects.derivative t
      ((v - s.base.objects.w).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (s.base.maps.G s.base.objects.w y))
        (s.base.maps.G (v - s.base.objects.w) y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d -
      ∫ y, d.q y * s.base.maps.P
        (v - s.base.objects.w) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d at h
  linarith

end Wiener.Resolutivity.Obstacle
end

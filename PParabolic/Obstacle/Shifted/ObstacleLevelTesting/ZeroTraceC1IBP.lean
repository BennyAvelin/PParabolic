/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ZeroTraceIBP
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SmoothIBP
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Zero-trace integration by parts against a C¹ scalar coefficient. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_zeroTrace_C1_ibp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (i : Fin n) (B : PParabolic.Space n → ℝ) (hB : ContDiff ℝ 1 B)
    (hBmem : MemLp B p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hdBmem : MemLp (fun x => fderiv ℝ B x (PParabolic.FunctionSpaces.Internal.basisVec i)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (∫ x, B x * v.val.snd x i ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ x, (fderiv ℝ B x) (PParabolic.FunctionSpaces.Internal.basisVec i) * v.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D = 0 := by
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_zeroTrace_ibp p hD i B (fun x => fderiv ℝ B x (PParabolic.FunctionSpaces.Internal.basisVec i)) hBmem hdBmem
  · intro φ hφ hc hs
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_supported_smooth_ibp i B φ hB hφ hc hs
end Wiener.Resolutivity.Obstacle
end

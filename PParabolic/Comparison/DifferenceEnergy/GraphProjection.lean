/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.ZeroTraceL2
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener

/-- The physical spatial gradient is a continuous linear projection of the actual mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.zeroTraceL2Gradient {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
  ((WithLp.sndL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD).subtypeL)

/-- The gradient projection retains the original gradient class literally. -/
private theorem zeroTraceL2Gradient_apply {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :
    PParabolic.Comparison.Internal.zeroTraceL2Gradient p hD z = z.val.1.val.snd := rfl
end Wiener

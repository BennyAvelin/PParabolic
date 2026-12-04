/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- Regularization uses the existing Euclidean spacetime-ball formula. -/
def balayage {n : ℕ} (p : Exponent) (D : ReferenceDomain n) (b : ℝ)
    (ψ : ObstacleDatum D b) : continuation D b → EReal :=
  fun z => Analysis.Comparison.lowerRegularization (continuation D b)
    (Supersolutions.Comparison.pointwiseReduction p (continuation D b) ψ.function) z.val

end PParabolic.GeneralReference

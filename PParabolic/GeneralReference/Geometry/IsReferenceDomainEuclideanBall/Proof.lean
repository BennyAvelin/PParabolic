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
public import PParabolic.GeneralReference.IsReferenceDomain
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Analysis.Geometry.EuclideanBall

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PParabolic.Internal.TierC

/-- A positive-radius Euclidean ball is open,
connected, bounded, and has Lipschitz boundary. -/
theorem isReferenceDomain_euclideanBall {n : ℕ} (R : ℝ) (hR : 0 < R) :
    PParabolic.GeneralReference.IsReferenceDomain (PParabolic.euclideanBall (n := n) R) := by
  exact ⟨PParabolic.Analysis.isOpen_euclideanBall (n := n) R,
    PParabolic.Analysis.isConnected_euclideanBall R hR,
    PParabolic.Analysis.isBounded_euclideanBall (n := n) R,
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR⟩

end PParabolic.Internal.TierC

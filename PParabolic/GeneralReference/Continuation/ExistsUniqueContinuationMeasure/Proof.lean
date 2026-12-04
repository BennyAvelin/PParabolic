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
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.Obstacle.ExistsUniqueObstacleMeasure.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- Specialize the unique
obstacle Riesz measure to the compact obstacle of capacity data. (manuscript, `def:riesz-measure`) (manuscript, `def:reduction`) (manuscript, `subsec:capacity-foundations`) (manuscript, `def:parabolic-capacity`) -/
theorem existsUnique_continuationMeasure {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.GeneralReference.CapacityDatum n) :
    ∃! μ : Measure (PParabolic.GeneralReference.continuation d.domain d.bottom),
      PParabolic.GeneralReference.IsPotentialRieszMeasure p
        (PParabolic.GeneralReference.continuation d.domain d.bottom)
        (PParabolic.GeneralReference.balayage p d.domain d.bottom
          (PParabolic.GeneralReference.compactObstacle d)) μ := by
  exact PParabolic.Internal.TierC.existsUnique_obstacleMeasure hn p hp
    d.domain d.bottom (PParabolic.GeneralReference.compactObstacle d)

end PParabolic.Internal.TierC

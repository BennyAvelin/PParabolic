-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage

public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem capacitaryMeasure_characterization {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n)
    (ν : Measure (cylinder d.toReferenceCylinder)) :
    IsPotentialRieszMeasure p (cylinder d.toReferenceCylinder)
      (fun z => balayage p d.domain d.bottom (compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩) ν ↔ ν = capacitaryMeasure hn p hp d :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.capacitaryMeasure_characterization ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

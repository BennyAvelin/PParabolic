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
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder

public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialLeOfIsSuperparabolic.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

/-- C6: a general finite-reference potential lies below every nonnegative local majorant. -/
theorem capacitaryPotential_le_of_isSuperparabolic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : CapacityDatum n) (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p (cylinder d.toReferenceCylinder) w)
    (hw0 : ∀ z ∈ cylinder d.toReferenceCylinder, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : cylinder d.toReferenceCylinder,
      (capacitaryPotential hn p hp d z : EReal) ≤ w z.val :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.capacitaryPotential_le_of_isSuperparabolic (hn := hn) (p := p) (hp := hp) (d := d) (w := w) (hw := hw) (hw0 := hw0) (hwa := hwa)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

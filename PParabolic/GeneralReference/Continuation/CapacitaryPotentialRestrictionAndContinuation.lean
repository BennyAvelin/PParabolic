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
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.HasZeroReferenceValues

public import PParabolic.GeneralReference.Continuation.CapacitaryPotentialRestrictionAndContinuation.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem capacitaryPotential_restriction_and_continuation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (d : CapacityDatum n) :
    (∀ z : cylinder d.toReferenceCylinder,
      capacitaryPotential hn p hp d z = continuationPotential hn p hp d
        ⟨z.val, z.property.1, z.property.2.1⟩) ∧
    ∃ u : Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom, u z.val = continuationPotential hn p hp d z) ∧
      HasZeroReferenceValues p d.domain d.bottom u ∧
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      IsPParabolic p (continuation d.domain d.bottom \ d.compactSet) u ∧
      IsPParabolic p (d.domain.carrier ×ˢ Ioi d.top) u :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.capacitaryPotential_restriction_and_continuation ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

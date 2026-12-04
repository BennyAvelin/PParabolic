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
public import PParabolic.GeneralReference.Capacity.CapacitaryMeasureCharacterization
public import PParabolic.GeneralReference.CapacitaryMeasure
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity

public import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.GeneralReference

theorem parabolicCapacity_top_independent {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : CapacityDatum n) (c : ℝ)
    (hbc : d.bottom < c)
    (hK : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom c) :
    parabolicCapacity hn p hp {d with top := c, bottom_lt_top := hbc, subset := hK} =
      parabolicCapacity hn p hp d :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierC.parabolicCapacity_top_independent ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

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
public import PParabolic.GeneralReference.Capacity.ParabolicCapacityTopIndependent.CapacityIdentities
public import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation.Proof

/-! The capacity equals the mass of the fixed continuation measure on the unchanged compact set, so changing the finite top leaves it unchanged. (manuscript, `def:reduction`) (manuscript, `def:parabolic-capacity`) (manuscript, `subsec:capacity-foundations`) -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The capacity is the mass of the fixed continuation measure on the unchanged compact set, so changing the finite top leaves it unchanged. -/
theorem parabolicCapacity_top_independent {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : GeneralReference.CapacityDatum n) (c : ℝ)
    (hbc : d.bottom < c)
    (hK : d.compactSet ⊆ spaceTimeCylinder d.domain.carrier d.bottom c) :
    GeneralReference.parabolicCapacity hn p hp
        {d with top := c, bottom_lt_top := hbc, subset := hK} =
      GeneralReference.parabolicCapacity hn p hp d := by
  let d' : GeneralReference.CapacityDatum n :=
    { d with top := c, bottom_lt_top := hbc, subset := hK }
  have hmeasure :
      GeneralReference.continuationMeasure hn p hp d' =
        GeneralReference.continuationMeasure hn p hp d := by
    exact (PParabolic.Internal.TierC.ParabolicCapacityTopIndependent.top_literal_objects
      hn p hp d c hbc hK).2.2.2
  have htop := PParabolic.Internal.TierC.capacitaryMeasure_continuation
    hn p hp d'
  have hbase := PParabolic.Internal.TierC.capacitaryMeasure_continuation
    hn p hp d
  calc
    GeneralReference.parabolicCapacity hn p hp d' =
        GeneralReference.continuationMeasure hn p hp d'
          (Subtype.val ⁻¹' d'.compactSet) := htop.2.2.2.1
    _ = GeneralReference.continuationMeasure hn p hp d
          (Subtype.val ⁻¹' d.compactSet) := by
      rw [hmeasure]
    _ = GeneralReference.parabolicCapacity hn p hp d := hbase.2.2.2.1.symm

end PParabolic.Internal.TierC

end

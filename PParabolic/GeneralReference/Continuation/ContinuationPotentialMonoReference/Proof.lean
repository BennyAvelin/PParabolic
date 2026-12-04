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
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Reference.Restriction

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- Nested continuation references
order the corresponding real continuation potentials when the compact set
and height agree. (manuscript, `eq:domain-capacity`) (manuscript, `prop:saturation`) (manuscript, `thm:upper-main`) -/
theorem continuationPotential_mono_reference {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d e : GeneralReference.CapacityDatum n)
    (hK : d.compactSet = e.compactSet) (ha : d.height = e.height)
    (hU : GeneralReference.continuation d.domain d.bottom ⊆
      GeneralReference.continuation e.domain e.bottom) :
    ∀ z : GeneralReference.continuation d.domain d.bottom,
      GeneralReference.continuationPotential hn p hp d z ≤
        GeneralReference.continuationPotential hn p hp e ⟨z.val, hU z.property⟩ := by
  intro z
  have hd : ∀ z : GeneralReference.continuation d.domain d.bottom,
      (GeneralReference.continuationPotential hn p hp d z : EReal) =
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := by
    exact (GeneralReference.continuationPotential_characterization hn p hp d
      (GeneralReference.continuationPotential hn p hp d)).mpr rfl
  have he : ∀ z : GeneralReference.continuation e.domain e.bottom,
      (GeneralReference.continuationPotential hn p hp e z : EReal) =
        GeneralReference.balayage p e.domain e.bottom
          (GeneralReference.compactObstacle e) z := by
    exact (GeneralReference.continuationPotential_characterization hn p hp e
      (GeneralReference.continuationPotential hn p hp e)).mpr rfl
  have hbal := PParabolic.GeneralReference.balayage_le_of_continuation_subset
    hn p hp d e hK ha hU z
  apply EReal.coe_le_coe_iff.mp
  calc
    (GeneralReference.continuationPotential hn p hp d z : EReal) =
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := hd z
    _ ≤ GeneralReference.balayage p e.domain e.bottom
        (GeneralReference.compactObstacle e) ⟨z.val, hU z.property⟩ := hbal
    _ = (GeneralReference.continuationPotential hn p hp e
        ⟨z.val, hU z.property⟩ : EReal) := (he ⟨z.val, hU z.property⟩).symm

end PParabolic.Internal.TierC

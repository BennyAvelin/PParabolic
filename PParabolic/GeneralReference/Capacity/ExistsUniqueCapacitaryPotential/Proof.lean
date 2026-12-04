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
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.Continuation.ExistsUniqueContinuationPotential.Proof

/-! Existence and uniqueness of the capacitary potential on the finite reference cylinder. (manuscript, `def:reduction`) (manuscript, `subsec:capacity-foundations`) -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open PParabolic.GeneralReference

namespace PParabolic.Internal.TierC

/-- Restrict the unique continuation representative to the finite cylinder. -/
theorem existsUnique_capacitaryPotential {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n) :
    ∃! v : cylinder d.toReferenceCylinder → ℝ,
      ∀ z, (v z : EReal) = PParabolic.GeneralReference.balayage p d.domain d.bottom
        (PParabolic.GeneralReference.compactObstacle d)
        ⟨z.val, z.property.1, z.property.2.1⟩ := by
  obtain ⟨v, hv, _⟩ :=
    PParabolic.Internal.TierC.existsUnique_continuationPotential hn p hp d
  refine ⟨fun z => v ⟨z.val, z.property.1, z.property.2.1⟩, ?_, ?_⟩
  · intro z
    exact hv ⟨z.val, z.property.1, z.property.2.1⟩
  · intro w hw
    funext z
    apply EReal.coe_injective
    exact (hw z).trans (hv ⟨z.val, z.property.1, z.property.2.1⟩).symm

end PParabolic.Internal.TierC

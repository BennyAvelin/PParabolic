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
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialLeOfIsSuperparabolic.OffCompactComparison

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open PParabolic.GeneralReference

namespace PParabolic.Internal.TierC

/-- The fixed finite-reference capacitary potential lies below every nonnegative superparabolic majorant on the reference cylinder. -/
theorem capacitaryPotential_le_of_isSuperparabolic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (w : Space n × ℝ → EReal)
    (hw : IsSuperparabolic p
      (PParabolic.GeneralReference.cylinder d.toReferenceCylinder) w)
    (hw0 : ∀ z ∈ PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
      (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ d.compactSet, (d.height : EReal) ≤ w z) :
    ∀ z : PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
      (PParabolic.GeneralReference.capacitaryPotential hn p hp d z : EReal) ≤
        w z.val := by
  exact PParabolic.Internal.TierC.CapacitaryPotentialLeOfIsSuperparabolic.comparison_on_cylinder hn p hp d w hw hw0 hwa

end PParabolic.Internal.TierC

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.GeneralReference.CapacitaryPotential

public import PParabolic.Capacity.WholeSpace.Balayage.CapacitaryPotentialLeWholeSpaceCompactBalayage.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- Restriction of global majorants gives the lower finite-reference bound. -/
theorem capacitaryPotential_le_wholeSpaceCompactBalayage {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (d : CapacityDatum n) (z : cylinder d.toReferenceCylinder) :
    (capacitaryPotential hn p hp d z : EReal) ≤
      wholeSpaceCompactBalayage hn p hp hp₂ d.compactSet d.isCompact d.height d.height_pos z.val :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.capacitaryPotential_le_wholeSpaceCompactBalayage ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.Capacity.WholeSpace.Balayage.CapacitaryPotentialLeWholeSpaceCompactBalayage.FiniteComparison

/-! (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`subsec:whole-space-potentials`, `subsec:singular-upper-proof`). -/
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PParabolic.Internal.TierD

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`subsec:whole-space-potentials`, `subsec:singular-upper-proof`). -/
theorem capacitaryPotential_le_wholeSpaceCompactBalayage {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (d : PParabolic.GeneralReference.CapacityDatum n)
    (z : PParabolic.GeneralReference.cylinder d.toReferenceCylinder) :
    (PParabolic.GeneralReference.capacitaryPotential hn p hp d z : EReal) ≤
      PParabolic.GeneralReference.wholeSpaceCompactBalayage hn p hp hp₂
        d.compactSet d.isCompact d.height d.height_pos z.val := by
  exact PParabolic.Internal.TierD.CapacitaryPotentialLeWholeSpaceCompactBalayage.capacitary_potential_le_whole_space_balayage hn p hp hp₂ d z

end PParabolic.Internal.TierD

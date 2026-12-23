/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageBounds.Bounds

/-! Proof of `PParabolic.GeneralReference.wholeSpaceCompactBalayage_bounds` (forthcoming revision of
arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`, `sec:discussion`,
`subsec:singular-source`, `subsec:whole-space-potentials`, `subsec:singular-upper-proof`).

-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

/-- (forthcoming revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`,
`sec:discussion`, `subsec:singular-source`, `subsec:whole-space-potentials`,
`subsec:singular-upper-proof`): the whole-space compact balayage lies between zero and its obstacle
height. -/
theorem PParabolic.Internal.TierD.wholeSpaceCompactBalayage_bounds {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : PParabolic.Space n × ℝ) :
    0 ≤ PParabolic.GeneralReference.wholeSpaceCompactBalayage
        hn p hp hp₂ K hK a ha z ∧
      PParabolic.GeneralReference.wholeSpaceCompactBalayage
        hn p hp hp₂ K hK a ha z ≤ (a : EReal) :=
  PParabolic.Internal.TierD.WholeSpaceCompactBalayageBounds.whole_space_balayage_bounds hn p hp hp₂ K hK a ha z

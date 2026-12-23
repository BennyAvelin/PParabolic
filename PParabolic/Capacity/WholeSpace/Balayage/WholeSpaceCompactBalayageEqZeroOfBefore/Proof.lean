/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageEqZeroOfBefore.Prehistory

/-! Proof of `PParabolic.GeneralReference.wholeSpaceCompactBalayage_eq_zero_of_before` (forthcoming
revision of arXiv:2610.26466, `def:reduction`, `subsec:capacity-foundations`, `sec:discussion`,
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
`subsec:singular-upper-proof`): the whole-space compact balayage vanishes at any point whose time is
no later than the time of every point in the obstacle. -/
theorem PParabolic.Internal.TierD.wholeSpaceCompactBalayage_eq_zero_of_before
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) (z : PParabolic.Space n × ℝ)
    (hz : ∀ y ∈ K, z.2 ≤ y.2) :
    PParabolic.GeneralReference.wholeSpaceCompactBalayage
        hn p hp hp₂ K hK a ha z = 0 :=
  PParabolic.Internal.TierD.WholeSpaceCompactBalayageEqZeroOfBefore.whole_space_balayage_eq_zero_before
    hn p hp hp₂ K hK a ha z hz

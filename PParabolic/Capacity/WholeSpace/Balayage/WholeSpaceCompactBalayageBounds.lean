-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage

public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageBounds.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- The constant obstacle height bounds the whole-space balayage everywhere. -/
theorem wholeSpaceCompactBalayage_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (z : Space n × ℝ) :
    0 ≤ wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ∧
      wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z ≤ (a : EReal) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.wholeSpaceCompactBalayage_bounds ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

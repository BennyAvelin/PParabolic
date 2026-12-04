-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.WholeSpaceCompactBalayage
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.OfBall

public import PParabolic.Capacity.WholeSpace.Balayage.WholeSpaceCompactBalayageLeBallAdd.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- Sufficiently large reference balls approximate the whole-space value uniformly inside. -/
theorem wholeSpaceCompactBalayage_le_ball_add {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (hK : IsCompact K) (a : ℝ) (ha : 0 < a)
    (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ (d : PParabolic.CapacityDatum n), Rδ ≤ d.radius → d.bottom ≤ b₀ →
        d.compactSet = K → d.height = a →
        ∀ z : cylinder (ofBall d).toReferenceCylinder,
          wholeSpaceCompactBalayage hn p hp hp₂ K hK a ha z.val ≤
            ((capacitaryPotential hn p hp (ofBall d) z + δ : ℝ) : EReal) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierD.wholeSpaceCompactBalayage_le_ball_add (hδ := hδ) (hb₀ := hb₀) ..
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic.GeneralReference
-- FROZEN_ANCHOR_SUFFIX_END

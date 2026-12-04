-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Capacity.API.IntrinsicWienerMeasure

public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set

namespace PParabolic

/-- Divergence of the elliptic dyadic Wiener series implies divergence of the
intrinsic Wiener series on the stationary cylinder at every positive height.

Assumes the elliptic Wiener series diverges (manuscript,
`eq:g-rough-elliptic-sum`) as the premise `hdiv`; this is the geometric step
of (manuscript, `prop:g-rough-divergence`). This differs from the statement of `prop:g-rough-divergence`, whose premise is
elliptic regularity of `0`. -/
theorem not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (hdiv : ¬ Summable (Elliptic.wienerDensity p hp D hD)) :
    ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierE.stationary_transfer (hn := hn) (p := p) (hp := hp) (hpn := hpn) (L := L) (Cstar := Cstar) (hL := hL) (hC := hC) (D := D) (hD := hD) (hDb := hDb) (h0 := h0) (hdiv := hdiv)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END

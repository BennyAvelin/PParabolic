-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

public import PParabolic.Wiener.StationaryCylinder.NotSummableEllipticWienerDensityOfIntrinsicStationary.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic

/-- Divergence of a stationary intrinsic series at a fixed positive height
and fixed admissible constants implies divergence of the elliptic dyadic series.

The reverse transfer uses the intrinsic Wiener terms (manuscript,
`def:wiener`) and stationary-cylinder comparison (manuscript,
`sec:g-rough-sec`), together with the dyadic density (manuscript,
`eq:g-rough-dyadic-density`) and elliptic Wiener series (manuscript,
`eq:g-rough-elliptic-sum`). It applies in particular to divergence supplied
by the criterion (manuscript, `cor:intrinsic-wiener-intro`). The constants are in the range
specified in the geometric examples (manuscript, `sec:g-examples`). -/
theorem not_summable_ellipticWienerDensity_of_intrinsic_stationary
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a)
    (hdiv : ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha)) :
    ¬ Summable (Elliptic.wienerDensity p hp D hD) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierE.stationary_reverse_transfer (hn := hn) (p := p) (hp := hp) (hpn := hpn) (L := L) (Cstar := Cstar) (hL := hL) (hC := hC) (D := D) (hD := hD) (hDb := hDb) (h0 := h0) (a := a) (ha := ha) (hdiv := hdiv)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END

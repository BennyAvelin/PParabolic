/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Capacity.API.IntrinsicWienerMeasure

import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.Assembly

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.Internal.TierE

/-- 
(manuscript, `sec:g-rough-sec`, `prop:g-rough-divergence`, `sec:g-examples`, `def:wiener`):
elliptic Wiener divergence implies stationary intrinsic Wiener divergence. -/
theorem stationary_transfer {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hdiv : ¬ Summable (PParabolic.Elliptic.wienerDensity p hp D hD)) :
    ∀ (a : ℝ) (ha : 0 < a),
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
        (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
        a ha) := by
  exact PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence.not_summable_intrinsic_of_elliptic_divergence
    hn p hp hpn L Cstar hL hC D hD hDb h0 hdiv

end PParabolic.Internal.TierE

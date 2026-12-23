/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

import PParabolic.Wiener.StationaryCylinder.NotSummableEllipticWienerDensityOfIntrinsicStationary.Assembly

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic.Internal.TierE

/-- 
(manuscript, `def:wiener`, `sec:g-examples`, `sec:g-rough-sec`, `def:elliptic-capacity`, `cor:intrinsic-wiener-intro`):
non-summability of the fixed stationary intrinsic series implies
non-summability of the elliptic Wiener density. -/
theorem stationary_reverse_transfer
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < (n : ℝ)) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a)
    (hdiv : ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
      (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC
        D hD hDb h0) a ha)) :
    ¬ Summable (PParabolic.Elliptic.wienerDensity p hp D hD) := by
  exact PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary.not_summable_elliptic_density_of_intrinsic
    hn p hp hpn L Cstar hL hC D hD hDb h0 a ha hdiv

end PParabolic.Internal.TierE

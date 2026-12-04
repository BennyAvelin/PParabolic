/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticRegular.Assembly

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic.Internal.TierE

/-- It provides the assembled rough-divergence result. -/
theorem stationary_rough_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpn : p.val < (n : ℝ)) (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∀ (a : ℝ) (ha : 0 < a),
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
        (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
        a ha) := by
  exact PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticRegular.not_summable_intrinsic_of_elliptic_regular
    hn p hp hpn L Cstar hL hC D hD hDb h0 hreg

end PParabolic.Internal.TierE

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Perron.API.IsRegularBoundaryPoint

import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.Assembly

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic

/-- The forward implication from elliptic to parabolic regularity for a stationary cylinder
(arXiv:2610.26466v1, `sec:g-rough-sec`, `sec:g-examples`, `def:regularity`).
The remark cited in `PParabolic.isRegularBoundaryPoint_stationaryCylinder_of_elliptic` is
`rem:g-stationary-equivalence` in the forthcoming revision of arXiv:2610.26466. -/
theorem Internal.TierE.stationary_regularity
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    IsRegularBoundaryPoint p (D ×ˢ Ioo (-1 : ℝ) 1) ⟨0, by
      rw [frontier_prod_eq]
      exact Or.inr ⟨h0, subset_closure (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩⟩ := by
  exact Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.is_regular_stationary_cylinder_of_elliptic
    hn p hp hpn D hD hDb h0 hreg

end PParabolic

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Perron.API.IsRegularBoundaryPoint

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic

/-- Elliptic regularity at the spatial origin implies parabolic regularity at
the space–time origin of the stationary cylinder.

Source (manuscript, `sec:g-rough-sec`), the forward direction of BBGP,
Theorem 3.9 (recalled in manuscript, `rem:g-stationary-equivalence`), in the
stationary example's setting. -/
theorem isRegularBoundaryPoint_stationaryCylinder_of_elliptic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    IsRegularBoundaryPoint p (D ×ˢ Ioo (-1 : ℝ) 1) ⟨0, by
      rw [frontier_prod_eq]
      exact Or.inr ⟨h0, subset_closure (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩⟩ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierE.stationary_regularity (hn := hn) (p := p) (hp := hp) (hpn := hpn) (D := D) (hD := hD) (hDb := hDb) (h0 := h0) (hreg := hreg)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticRegular.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic

/-- At an elliptically regular origin, the stationary intrinsic Wiener series
diverges for every positive height at any fixed `L > 4` and `Cstar > 0`.

Source (manuscript, `prop:g-rough-divergence`), in the setting of
(manuscript, `sec:g-rough-sec`), with the terms from (manuscript,
`def:wiener`). The constants are in the range specified in the geometric
examples (manuscript, `sec:g-examples`). -/
theorem not_summable_intrinsicWienerTerm_stationary_of_elliptic_regular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PParabolic.Internal.TierE.stationary_rough_divergence (hn := hn) (p := p) (hp := hp) (hpn := hpn) (L := L) (Cstar := Cstar) (hL := hL) (hC := hC) (D := D) (hD := hD) (hDb := hDb) (h0 := h0) (hreg := hreg)
  -- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end PParabolic
-- FROZEN_ANCHOR_SUFFIX_END

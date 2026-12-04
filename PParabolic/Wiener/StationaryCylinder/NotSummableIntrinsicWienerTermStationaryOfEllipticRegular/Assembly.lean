/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

import PParabolic.Boundary.API.IntrinsicCriterion
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic
import PParabolic.Wiener.StationaryCylinder.NotSummableEllipticWienerDensityOfIntrinsicStationary
import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence
import Mathlib.Tactic.NormNum

/-! Provider-specific assembly for the elliptic regularity implication. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticRegular

/-- (manuscript, `prop:g-rough-divergence`): Elliptic boundary regularity gives
non-summability of the stationary intrinsic Wiener terms at every positive
height. -/
theorem not_summable_intrinsic_of_elliptic_regular {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (hreg : PParabolic.Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∀ (a : ℝ) (ha : 0 < a),
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
        (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
        a ha) := by
  have hregular :=
    PParabolic.isRegularBoundaryPoint_stationaryCylinder_of_elliptic
      hn p hp hpn D hD hDb h0 hreg
  obtain ⟨c⟩ := PParabolic.intrinsicWienerCertificate_exists hn p (Or.inr hp)
  have hzero : (0 : PParabolic.Space n × ℝ) ∈
      frontier (D ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [frontier_prod_eq]
    exact Or.inr ⟨h0, subset_closure (by norm_num :
      (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩
  have hcriterion := PParabolic.wienerCriterion_intrinsic c
      (D ×ˢ Ioo (-1 : ℝ) 1) (hD.prod isOpen_Ioo)
      (hDb.prod (Metric.isBounded_Ioo (-1 : ℝ) 1)) hzero
  let T := PParabolic.stationaryCylinderIntrinsicData p hp c.L c.Cstar
    c.hL c.hC D hD hDb h0
  have hheight : ∀ (a : ℝ) (ha : 0 < a),
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha) := by
    simpa only [T, PParabolic.stationaryCylinderIntrinsicData] using
      hcriterion.mp hregular
  have hdivOne :
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T 1 zero_lt_one) :=
    hheight 1 zero_lt_one
  have hdivElliptic :=
    PParabolic.not_summable_ellipticWienerDensity_of_intrinsic_stationary
      hn p hp hpn c.L c.Cstar c.hL c.hC D hD hDb h0 1 zero_lt_one hdivOne
  exact PParabolic.not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence
    hn p hp hpn L Cstar hL hC D hD hDb h0 hdivElliptic

end PParabolic.Internal.TierE.NotSummableIntrinsicWienerTermStationaryOfEllipticRegular

end

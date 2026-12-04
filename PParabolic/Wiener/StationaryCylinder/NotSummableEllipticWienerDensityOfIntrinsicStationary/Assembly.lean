/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData

import PParabolic.Boundary.Wiener.IntrinsicTail
import PParabolic.Wiener.StationaryCylinder.NotSummableEllipticWienerDensityOfIntrinsicStationary.SeriesTransfer

/-! Assembly step for the stationary intrinsic Wiener density criterion. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary

/-- Non-summability of the fixed stationary intrinsic series implies
non-summability of the elliptic Wiener density. -/
theorem not_summable_elliptic_density_of_intrinsic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h0 : (0 : PParabolic.Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a)
    (hdiv : ¬ Summable (PParabolic.intrinsicWienerTerm hn p (Or.inr hp)
      (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0)
      a ha)) :
    ¬ Summable (PParabolic.Elliptic.wienerDensity p hp D hD) := by
  intro hdensity
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0
  obtain ⟨J, hJ3, hJradius, _hRadiusMonotone, hrestore⟩ :=
    PParabolic.exists_intrinsic_radius_bound_and_summable_of_tail hn p hp T a ha
  have hJ : ∀ j : ℕ, J ≤ j →
      3 ≤ j ∧ PParabolic.intrinsicRadius p j a ha ≤ 1 := by
    intro j hj
    exact ⟨le_trans hJ3 hj, hJradius j hj⟩
  have htail : Summable (fun m : ℕ =>
      PParabolic.intrinsicWienerTerm hn p (Or.inr hp) T a ha (J + m)) :=
    summable_intrinsic_tail_of_elliptic_density
      hn p hp hpn L Cstar hL hC D hD hDb h0
      a ha J hJ hdensity
  exact hdiv (hrestore htail)

end PParabolic.Internal.TierE.NotSummableEllipticWienerDensityOfIntrinsicStationary

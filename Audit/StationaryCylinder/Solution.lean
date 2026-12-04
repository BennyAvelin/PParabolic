/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Elliptic.IsRegularBoundaryPoint
public import PParabolic.Elliptic.WienerDensity
public import PParabolic.Perron.API.IsRegularBoundaryPoint
public import PParabolic.Wiener.StationaryCylinder.NotSummableEllipticWienerDensityOfIntrinsicStationary
public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticRegular
public import PParabolic.Wiener.StationaryCylinder.NotSummableIntrinsicWienerTermStationaryOfEllipticWienerDivergence

/-! Comparator solution declarations for StationaryCylinder. -/

@[expose] public section

namespace PParabolic.Comparator.StationaryCylinder
end PParabolic.Comparator.StationaryCylinder

namespace PParabolic

section solution_001

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Set

open PParabolic

theorem _root_.PParabolic.Comparator.StationaryCylinder.not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (hdiv : ¬ Summable (Elliptic.wienerDensity p hp D hD)) :
    ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha) := by
  first | exact PParabolic.not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence | (apply PParabolic.not_summable_intrinsicWienerTerm_stationary_of_ellipticWienerDivergence; all_goals assumption)

end solution_001

end PParabolic

namespace PParabolic.Comparator.StationaryCylinder

end PParabolic.Comparator.StationaryCylinder

namespace PParabolic

section solution_002

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Filter MeasureTheory Set

open scoped ContDiff Topology

open PParabolic

theorem _root_.PParabolic.Comparator.StationaryCylinder.isRegularBoundaryPoint_stationaryCylinder_of_elliptic
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    IsRegularBoundaryPoint p (D ×ˢ Ioo (-1 : ℝ) 1) ⟨0, by
      rw [frontier_prod_eq]
      exact Or.inr ⟨h0, subset_closure (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)⟩⟩ := by
  first | exact PParabolic.isRegularBoundaryPoint_stationaryCylinder_of_elliptic | (apply PParabolic.isRegularBoundaryPoint_stationaryCylinder_of_elliptic; all_goals assumption)

end solution_002

end PParabolic

namespace PParabolic.Comparator.StationaryCylinder

end PParabolic.Comparator.StationaryCylinder

namespace PParabolic

section solution_003

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Filter MeasureTheory Set

open scoped ContDiff Topology

open PParabolic

theorem _root_.PParabolic.Comparator.StationaryCylinder.not_summable_ellipticWienerDensity_of_intrinsic_stationary
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (a : ℝ) (ha : 0 < a)
    (hdiv : ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha)) :
    ¬ Summable (Elliptic.wienerDensity p hp D hD) := by
  first | exact PParabolic.not_summable_ellipticWienerDensity_of_intrinsic_stationary | (apply PParabolic.not_summable_ellipticWienerDensity_of_intrinsic_stationary; all_goals assumption)

end solution_003

end PParabolic

namespace PParabolic.Comparator.StationaryCylinder

end PParabolic.Comparator.StationaryCylinder

namespace PParabolic

section solution_004

set_option autoImplicit false

set_option relaxedAutoImplicit false

open Filter MeasureTheory Set

open scoped ContDiff Topology

open PParabolic

theorem _root_.PParabolic.Comparator.StationaryCylinder.not_summable_intrinsicWienerTerm_stationary_of_elliptic_regular
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (h0 : (0 : Space n) ∈ frontier D)
    (hreg : Elliptic.IsRegularBoundaryPoint p D hD hDb ⟨0, h0⟩) :
    ∀ (a : ℝ) (ha : 0 < a), ¬ Summable (intrinsicWienerTerm hn p (Or.inr hp)
      (stationaryCylinderIntrinsicData p hp L Cstar hL hC D hD hDb h0) a ha) := by
  first | exact PParabolic.not_summable_intrinsicWienerTerm_stationary_of_elliptic_regular | (apply PParabolic.not_summable_intrinsicWienerTerm_stationary_of_elliptic_regular; all_goals assumption)

end solution_004

end PParabolic

namespace PParabolic.Comparator.StationaryCylinder

end PParabolic.Comparator.StationaryCylinder

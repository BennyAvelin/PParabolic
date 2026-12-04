/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadPredicate
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.OrderedAffineTestComparison
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumWeakSubsolution
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredRadialDatum

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds

@[expose] public section

noncomputable section

open MeasureTheory
open Filter
open scoped ContDiff

namespace PParabolic.Internal.TierE
/-- A nonnegative
constant load places the squared datum below its affine solution a.e.; at zero
load, every pair of constant bounds for the datum on `D` also bounds the
solution a.e. -/
theorem te_e2a_datum_bounds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb : te_e2a_load_pred p D te_e2a_squaredDatum f b) :
    (0 ≤ f → ∀ᵐ x ∂volume.restrict D,
      te_e2a_squaredDatum x ≤ b.toFun x) ∧
    (f = 0 → ∀ lower upper : ℝ,
      (∀ x ∈ D, lower ≤ te_e2a_squaredDatum x) →
      (∀ x ∈ D, te_e2a_squaredDatum x ≤ upper) →
      (∀ᵐ x ∂volume.restrict D, lower ≤ b.toFun x) ∧
      (∀ᵐ x ∂volume.restrict D, b.toFun x ≤ upper)) :=
  PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.squared_datum_solution_ae_bounds
    hn p hp hD hDb f b hb
end PParabolic.Internal.TierE

end

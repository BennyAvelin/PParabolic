/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadPredicate
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineTimeLiftAssembly
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.BoundedAffineLoad
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds

@[expose] public section
set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace PParabolic.Internal.TierE
/-- The bounded affine load has one
continuous p-parabolic representative on the fixed unit time strip. -/
theorem te_e2a_strip_rep {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hload : te_e2a_load_pred p D te_e2a_squaredDatum f b) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      U =ᵐ[volume.restrict (D ×ˢ Ioo (0 : ℝ) 1)]
        (fun z => b.toFun z.1 - f * z.2) ∧
      PParabolic.IsPParabolic p (D ×ˢ Ioo (0 : ℝ) 1) U :=
  PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.exists_continuous_unit_strip_lift_of_squared_datum
    hn p hp hpn hD hDb f b hload
end PParabolic.Internal.TierE

end

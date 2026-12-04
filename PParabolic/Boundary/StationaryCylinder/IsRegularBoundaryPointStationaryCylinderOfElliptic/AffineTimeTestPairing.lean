/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Dirichlet.StationaryLift

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadPredicate
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineTimeSignedSpatialSection

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace PParabolic.Internal.TierE

set_option linter.style.haveILetI false in
/-- Every signed compact smooth
strip test satisfies the weak equation for the affine time lift of an affine
elliptic load solution. -/
theorem te_e2a_lift_test {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hload : te_e2a_load_pred p D g f b) (a c : ℝ) (hac : a < c)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a c)) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun z => b.toFun z.1 - f * z.2)
      (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) φ.val z
      ∂volume.restrict (D ×ˢ Ioo a c)) = 0 := @PParabolic.Elliptic.Internal.Comparison.integral_affine_lift_weak_pairing_eq_zero n p D hD hDb g f b hload a c hac φ


end PParabolic.Internal.TierE

end

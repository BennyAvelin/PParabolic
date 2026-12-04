/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Dirichlet.StationaryLift
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import PParabolic.Regularity.Continuity.LocalSourceBounds

/-! Affine stationary lifts on finite open time strips. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter

namespace PParabolic.Internal.TierE

/-- The affine stationary
 lift has its full energy and the local carriers on any finite open strip. -/
theorem te_e2a_lift_energy {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (f a c : ℝ) (_hac : a < c) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c
        (fun z => b.toFun z.1 - f * z.2)
        (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (D ×ˢ Ioo a c) (fun z => b.toFun z.1 - f * z.2) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D ×ˢ Ioo a c) (fun z => b.toFun z.1 - f * z.2)
        (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) := @PParabolic.Elliptic.Internal.Comparison.has_full_energy_affine_time_lift n p D hD hDb b f a c _hac


end PParabolic.Internal.TierE

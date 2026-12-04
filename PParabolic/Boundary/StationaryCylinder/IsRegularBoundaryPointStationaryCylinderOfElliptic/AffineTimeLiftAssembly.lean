/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Dirichlet.StationaryLift

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineTimeTestPairing
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineTimeStripEnergy
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace PParabolic.Internal.TierE

/-- The affine elliptic load gives an
actual parabolic weak solution on each bounded open time strip. Its full
energy gradient is shared by the raw lift and every spatial representative
equal to the affine witness almost everywhere. -/
theorem te_e2a_lift {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hload : te_e2a_load_pred p D g f b) (a c : ℝ) (hac : a < c) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c
        (fun z => b.toFun z.1 - f * z.2) G ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a c)
        (fun z => b.toFun z.1 - f * z.2) ∧
      ∀ v : PParabolic.Space n → ℝ,
        b.toFun =ᵐ[volume.restrict D] v →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c
          (fun z => v z.1 - f * z.2) G ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a c)
          (fun z => v z.1 - f * z.2) := @PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad.is_weak_solution_sub_time n p D hD hDb g f b hload a c hac


end PParabolic.Internal.TierE

end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Dirichlet.StationaryLift

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineTimeStripRepresentative
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace PParabolic.Internal.TierE

/-- For a fixed continuous representative of the affine time lift, one time in the
unit strip gives a continuous spatial representative of the elliptic witness. -/
theorem te_e2a_slice {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hUeq : U =ᵐ[volume.restrict (D ×ˢ Ioo (0 : ℝ) 1)]
      (fun z => b.toFun z.1 - f * z.2))
    (hUpara : PParabolic.IsPParabolic p (D ×ˢ Ioo (0 : ℝ) 1) U) :
    ∃ t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧
      ∃ v : PParabolic.Space n → ℝ,
        v =ᵐ[volume.restrict D] b.toFun ∧
        ContinuousOn v D ∧
        ∀ x, v x = U (x, t) + f * t := @PParabolic.Elliptic.Internal.Comparison.exists_continuous_representative_of_affine_lift n p D f b U hUeq hUpara


end PParabolic.Internal.TierE

end

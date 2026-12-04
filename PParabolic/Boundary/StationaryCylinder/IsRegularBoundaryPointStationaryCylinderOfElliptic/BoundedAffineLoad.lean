/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadSolutionAssembly
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineSupportedLoadAssembly
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumAffineBounds
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredRadialDatum

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.SquaredDatumBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff

namespace PParabolic.Internal.TierE
/-- Every affine
solution with squared datum on a bounded open domain is essentially bounded.
The bound is the dimension times the squared coordinate radius plus the
two-sided excess from one zero-load solution with the same datum. -/
theorem te_e2a_bounded_load {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : ℝ) (b : FunctionSpaces.W1pFunction D p.q)
    (hb : te_e2a_load_pred p D te_e2a_squaredDatum f b) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M :=
  PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.ae_bounded_of_squared_datum
    hn p hp hpn hD hDb f b hb
end PParabolic.Internal.TierE

end

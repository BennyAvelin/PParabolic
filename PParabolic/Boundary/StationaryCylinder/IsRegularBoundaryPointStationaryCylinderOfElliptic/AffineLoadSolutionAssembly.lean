/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Elliptic.Dirichlet.AffineSolutions

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadAttainment
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadPredicate

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PParabolic.Internal.TierE

/-- The affine
minimizer supplies one `W1pFunction` whose trace and physical flux equation
use the same datum and load. -/
theorem te_e2a_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ ∞ g) (f : ℝ) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
      te_e2a_load_pred p D g f b := @PParabolic.Elliptic.Internal.Comparison.exists_has_affine_constant_load n hn p hp hpn D hD hDb g hg f


end PParabolic.Internal.TierE

end

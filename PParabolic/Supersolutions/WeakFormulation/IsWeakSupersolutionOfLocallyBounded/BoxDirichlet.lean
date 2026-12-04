/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.BoxOperator

/-! Identifications between the selected local frame and its direct box faces.-/

public section
set_option autoImplicit false

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

/-- The direct face agrees
with the selected frame's literal parabolic face.-/
theorem dirichlet_face_eq {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) :
    PParabolic.Analysis.Comparison.comparisonBoundary B.outerLo B.outerHi
      B.bottomTime B.topTime = PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerParabolicFace B := by
  rfl

/-- The direct open
cylinder agrees with the selected frame's open outer box.-/
theorem dirichlet_open_eq {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) :
    PParabolic.Analysis.Comparison.comparisonBox B.outerLo B.outerHi
      B.bottomTime B.topTime = PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerOpen B := by
  rfl

/-- The direct closed
cylinder agrees with the closure of the selected frame's open outer box.-/
theorem dirichlet_closed_eq {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.LocalBoxFrame U u z) :
    PParabolic.Dirichlet.Comparison.closedComparisonBox B.outerLo B.outerHi
      B.bottomTime B.topTime = PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed B := by
  rw [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.outerClosed_eq_closedCylinder]
  rfl

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

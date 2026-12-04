/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.ExteriorDensity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Comparison
namespace Wiener.Resolutivity.Dirichlet

/-- Exterior density at the given boundary point. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exterior_density_at_boundary {n : ℕ} (hn : 2 ≤ n)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D) :
    ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧ ∀ s : ℝ, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
        volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) :=
  PParabolic.Dirichlet.Internal.Comparison.lipschitz_boundary_exterior_density hn D ho hl x0 hx0
end Wiener.Resolutivity.Dirichlet

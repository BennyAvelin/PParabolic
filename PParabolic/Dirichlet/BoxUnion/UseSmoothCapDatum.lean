/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Wiener
namespace Wiener.Resolutivity.Dirichlet

/-- The smooth datum is fixed at the given boundary point and radius. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.smooth_cap_datum_at_point {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) (hr : 0 < r) :
    ∃ g : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) :=
  PParabolic.Dirichlet.Internal.Comparison.exists_smooth_lateral_cap_datum x0 r hr
end Wiener.Resolutivity.Dirichlet

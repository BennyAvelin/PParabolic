/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EnergyPaths
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointSlopeBridge
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Identity of the weak-limit and endpoint Euler slopes. -/
@[expose] public section
open Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The weak-limit Euler slope agrees with the endpoint affine slope. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_source_slope_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b) (N : ℕ)
    (w : Fin (N + 2) → PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile p hD hab N w = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (Nat.zero_lt_succ N) w := by
  rw [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_eq]
  funext t
  simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.sourceEulerDualProfile, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile, map_sub]
  rfl
end Wiener.Resolutivity.Dirichlet
end

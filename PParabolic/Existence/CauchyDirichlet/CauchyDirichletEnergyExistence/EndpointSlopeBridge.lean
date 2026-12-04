/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointHelper
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The endpoint slope is the actual source Euler dual profile. -/
@[expose] public section
open Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The affine endpoint slope and Euler slope agree at every time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_eq {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {a b : ℝ} (hab : a < b) (N : ℕ)
    (w : Fin (N + 2) → PParabolic.MixedGraph p hD) :
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (Nat.zero_lt_succ N) w =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ N) (fun k =>
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (N + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w k.succ - w k.castSucc))) := by
  funext t
  simp only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative, PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile, map_smul]
end Wiener.Resolutivity.Dirichlet
end

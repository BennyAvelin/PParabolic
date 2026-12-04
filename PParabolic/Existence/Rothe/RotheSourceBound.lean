/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesBase
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform bounds for affine interpolants from their Euler knots. -/

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_affine_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (B : ℝ)
    (hbound : ∀ k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ≤ B)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ≤ B := by
  rw [← PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_source_eq d N hN u t]
  exact PParabolic.FunctionSpaces.Internal.Evolution.norm_affinePath_le d.T_pos (show 0 < N by omega) _ hbound t

end Wiener.Existence.Rothe
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

/-- A bound at every source knot also bounds its affine path at every time. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_affine_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (B : ℝ) (hbound : ∀ k, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k)‖ ≤ B)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) : ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ≤ B := by
  rw [← PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_affine_source_eq d N hN u t]
  exact PParabolic.FunctionSpaces.Internal.Evolution.norm_affinePath_le d.T_pos (show 0 < N by omega) _ hbound t

end Wiener.Resolutivity.Obstacle
end

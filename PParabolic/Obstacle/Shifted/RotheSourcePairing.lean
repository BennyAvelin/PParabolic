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

/-- The source affine path satisfies the displayed pairing identity. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_affine_pairing_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (hzero : u 0 = 0) (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u 0)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
      ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  have h0 : inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u 0)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) = 0 := by
    calc
      _ = inner ℝ (0 : d.H) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) :=
        congrArg (fun z : d.H => inner ℝ z
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_affine_initial_zero d N hN u hzero)
      _ = 0 := inner_zero_left _
  rw [h0, zero_add]
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_primitive_zero d N hN u hzero v t

end Wiener.Resolutivity.Obstacle
end

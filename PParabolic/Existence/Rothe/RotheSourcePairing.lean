/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheTracesBase
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The scalar primitive identity for a generic affine Euler path. -/

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_affine_pairing_identity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (hzero : u 0 = 0) (v : d.V)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
    inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
      ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t := by
  have h0 : inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) = 0 := by
    rw [PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_affine_initial_zero d N hN u hzero]
    exact inner_zero_left _
  rw [h0, zero_add]
  exact PParabolic.Existence.Internal.Existence.Rothe.rothe_euler_primitive_zero d N hN u hzero v t

end Wiener.Existence.Rothe
end

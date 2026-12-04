/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.Types
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.KnotBound
import PParabolic.Obstacle.Shifted.RotheSourceBound
import PParabolic.Obstacle.Shifted.RotheSourcePairing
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

/-- The energy bound and Euler identity hold for every source Euler family. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_euler_affine_bound_pairing {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n)
    (d : PParabolic.ShiftedObstacleData n p) :
    ∃ B : ℝ, ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V), PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataEulerC6EulerRelation d epsilon he N hN u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val‖ ≤ B) ∧
      (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
        inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.val)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
        inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u 0)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
          ∫ τ, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u τ.val v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) := by
  obtain ⟨B, hb⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_every_euler_family_knot_bound hn d
  refine ⟨B, ?_⟩
  intro epsilon he N hN u hu
  constructor
  · intro t
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_affine_bound d N hN u B (hb epsilon he N hN u hu) t
  · intro v t
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_affine_pairing_identity d N hN u hu.initial_eq v t
end Wiener.Resolutivity.Obstacle
end

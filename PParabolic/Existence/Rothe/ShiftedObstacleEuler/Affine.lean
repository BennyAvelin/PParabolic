/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.ShiftedObstacleEuler.KnotBound
public import PParabolic.Existence.Rothe.RotheSourceBound
public import PParabolic.Existence.Rothe.RotheSourcePairing
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform affine path bounds and source pairing identities for generic C6 families. -/

@[expose] public section
noncomputable section
open MeasureTheory
open Wiener.Evolution
open Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.c6_euler_affine_bound_pairing {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ B : ℝ, ∀ (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
      (u : Fin (N + 1) → d.V),
      PParabolic.Existence.Internal.Existence.Rothe.EvolutionEulerC6EulerRelation d epsilon he N hN u →
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val‖ ≤ B) ∧
      (∀ (v : d.V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u t.val)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) =
        inner ℝ (PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d N hN u 0)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) +
          ∫ τ, PParabolic.Existence.Internal.Existence.Rothe.eulerDPath d N hN u τ.val v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) t) := by
  obtain ⟨B, hb⟩ := PParabolic.Existence.Internal.Existence.Rothe.c6_every_euler_family_knot_bound d
  refine ⟨B, ?_⟩
  intro epsilon he N hN u hu
  constructor
  · intro t
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_affine_bound d N hN u B
      (hb epsilon he N hN u hu) t
  · intro v t
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_affine_pairing_identity d N hN u hu.initial_eq v t

end Wiener.Existence.Rothe
end

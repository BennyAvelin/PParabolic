/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheAffineObservationAE
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Almost-everywhere representatives of source scalar observations. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000
open MeasureTheory Filter
open scoped Topology
open Wiener.Evolution Wiener.Resolutivity.Obstacle

namespace Wiener.Existence.Rothe

/-- The scalar observation represents the source Hilbert pairing. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rothe_source_observation_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p
      (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) (v : d.V),
      let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T] (fun t => inner ℝ (J (u t)) (J v)) := by
  intro u v J
  exact @PParabolic.Existence.Internal.Existence.Rothe.rothePairObservation_ae d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance J p d.T v u

end Wiener.Existence.Rothe
end

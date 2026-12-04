/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RothePairObservation
public import PParabolic.Existence.Rothe.Legacy.CData
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

/-- The scalar observation represents the source Hilbert pairing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_observation_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (u : Lp d.V p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) (v : d.V),
    let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      inferInstance inferInstance J p d.T v u : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun t => inner ℝ (J (u t)) (J v)) := by
  intro u v J
  exact @PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation_ae d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance J p d.T v u
end Wiener.Resolutivity.Obstacle
end

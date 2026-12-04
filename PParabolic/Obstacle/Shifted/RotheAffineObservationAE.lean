/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RothePairObservation
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.Obstacle.Shifted.RotheAffineObservation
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

/-- The observation of the graph affine class is the source affine pairing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_affine_observation_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    letI : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    letI : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    ∀ (N : ℕ) (hN : 1 ≤ N) (knots : Fin (N + 1) → d.V) (v : d.V),
    let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    let us := @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheAffineKnotsLp d.V
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      p d.T d.T_pos N (by omega) knots
    (@PParabolic.Existence.Internal.Resolutivity.Obstacle.rothePairObservation d.V d.H
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
      inferInstance inferInstance J p d.T v us : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → ℝ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
      (fun t => inner ℝ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN knots t.val) (J v)) := by
  intro N hN knots v J us
  have h := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_affine_observation_ae d.V d.H
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    inferInstance inferInstance J p d.T d.T_pos N (by omega) knots v
  filter_upwards [h] with t ht
  have heq : PParabolic.FunctionSpaces.Internal.Evolution.affinePath d.T_pos (show 0 < N by omega) (fun k => J (knots k))
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN knots t.val :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_euler_affine_source_eq d N hN knots (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact ht.trans (congrArg (fun z : d.H => inner ℝ z (J v)) heq)
end Wiener.Resolutivity.Obstacle
end

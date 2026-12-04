/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerDualBudget
import PParabolic.Obstacle.Shifted.EulerTimeTransport
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDualNormsGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDualNormsGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDualNormsDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDualNormsDualNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourcePAtBarXStarBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm d epsilon he N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u))‖ ≤
        B ^ (1 / p.conjugate) := by
  let f := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPPath_memLp d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)
  refine ⟨hf, ?_⟩
  have hb : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ^ p.dual.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B := by
    simpa only [f, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerPAtBarNorm, PParabolic.Exponent.dual_val] using hB
  simpa only [PParabolic.Exponent.dual_val] using
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormBoundFromSubtype d.T p.dual f hf B hb

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceDStepXStarBound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N+1) → d.V) (B : ℝ)
    (hB : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm d N hN u t.val ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B) :
    ∃ hf : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T),
      ‖hf.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u)‖ ≤ B ^ (1 / p.conjugate) := by
  let f := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u
  have hf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStep_memLp d N hN u
  refine ⟨hf, ?_⟩
  have hb : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, ‖f t.val‖ ^ p.dual.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) ≤ B := by
    simpa only [f, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerDStepNorm, PParabolic.Exponent.dual_val] using hB
  simpa only [PParabolic.Exponent.dual_val] using
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerSourceTimeNormBoundFromSubtype d.T p.dual f hf B hb
end Wiener.Resolutivity.Obstacle
end

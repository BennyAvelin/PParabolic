/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.OrderedObstacleComparison.TimeIntegrability
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18FiniteXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

/-- The actual time and flux pairings of a variational-inequality test are integrable. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_finite_pairings {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u z : d.X) (du : d.XStar) :
    Integrable (fun t => du.val t (z.val t)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    Integrable (fun y => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y))
      (G z y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  constructor
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c18_time_pairing_integrable d du z
  · exact PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeShiftedFlux_memLp d (G u))
      (Lp.memLp (G z))
end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.FunctionSpaces.TimeDependent.StrongTimeAveraging
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.Evolution
namespace Wiener.Resolutivity.Obstacle

/-- Uniform cell means contract and converge over every positive mesh size. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_all_uniform_averages (T : ℝ) (hT : 0 < T) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (g : Lp E q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)),
      (∀ j, ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT (show 0 < j + 1 by omega) g‖ ≤ ‖g‖) ∧
      Tendsto (fun j => PParabolic.Existence.Internal.Resolutivity.Obstacle.rot144UniformTimeAverageLp hq hT
        (show 0 < j + 1 by omega) g) atTop (𝓝 g) := by
  intro E _ _ _ q _ hq g
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_uniformTimeAverageProfile_tendsto hq hT (fun j => j + 1)
    (fun j => by omega) (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.tendsto_uniformStep_succ 0 T) g
end Wiener.Resolutivity.Obstacle
end

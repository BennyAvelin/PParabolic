/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.RegularizedEnergySupport
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_step2_sup_from_time {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (w : d.X)
    (UPath : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T) (c C : ℝ)
    (hc : 0 < c) (hC : 0 < C)
    (htime : ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      if p.val ≤ 2 then
        (1 / 2 : ℝ) * ‖UPath s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          C * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d s.val +
            C * (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val +
            s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val
      else
        (1 / 2 : ℝ) * ‖UPath s‖ ^ 2 +
            c * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) s.val ≤
          s.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d s.val) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20SupNormSquared d UPath t +
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20GradientIntegral d (maps.G w) t.val ≤
        ((2 + 1 / c) * max C 1) * (if p.val ≤ 2 then
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20BackgroundIntegral d t.val +
            (d.delta : ℝ) ^ p.val * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val +
            t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val
        else
          t.val * ‖d.q‖ ^ 2 * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC20VolumeIntegral d t.val) := by
  intro t
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_sup_bound n p d maps.G w UPath c C hc hC t htime

end Wiener.Resolutivity.Obstacle
end

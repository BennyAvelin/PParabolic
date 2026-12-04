/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Existence.Rothe.Legacy.EulerCellContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory
open scoped ENNReal Topology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheValidTimeVNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheValidTimeVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheValidTimeDualNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheValidTimeDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

/-- The source operator on a time carrying its common-good-time witness. -/
noncomputable def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) : StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v

/-- Continuity of the source operator is proved at each time with its actual
common-good-time witness. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    Continuous (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime d epsilon he t ht) := by
  change Continuous (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht)
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_continuous d epsilon he t ht

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v w : d.V) :
    0 ≤ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime d epsilon he t ht v -
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime d epsilon he t ht w) (v-w) := by
  change 0 ≤ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v -
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht w) (v-w)
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_monotone d epsilon he t ht v w

private theorem rotheCommonSourceBAtValidTime_growth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheCommonSourceBAtValidTime d epsilon he t ht v‖ ≤
        M * (1 + ‖v‖ ^ (p.val - 1)) := by
  change ∃ M : ℝ, 0 ≤ M ∧ ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v‖ ≤
        M * (1 + ‖v‖ ^ (p.val - 1))
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_growth d epsilon he t ht

end Wiener.Resolutivity.Obstacle
end

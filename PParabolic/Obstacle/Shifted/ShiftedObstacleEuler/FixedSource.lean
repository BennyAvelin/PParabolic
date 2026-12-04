/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler.FixedSourceBody
import PParabolic.Obstacle.Shifted.ShiftedObstacleEuler
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- Source Euler existence and bounds with the structural constant fixed before
the represented datum, epsilon, and N, and with the product flux expressed by
the same joint gradient map. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_c6_fixed_source (p : PParabolic.Exponent) {n : ℕ} (hn : 1 ≤ n)
    (center : PParabolic.Space n) (radius T : ℝ) (hT : 0 < T)
    (aQ : {y : PParabolic.Space n × ℝ // y ∈ PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder center radius T} → PParabolic.HilbertVec n)
    (delta : NNReal) (qNorm hNorm : ℝ) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFixedSource p hn center radius T hT aQ delta qNorm hNorm := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6JointFixedSource_from_production hn center radius T hT aQ delta qNorm hNorm

end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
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
open MeasureTheory Filter Wiener
open scoped ENNReal Topology
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d :=
  ⟨PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d⟩

private theorem c30_c11_value_map_source_choice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d = Classical.choose (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap
  rfl

private theorem c30_c11_gradient_map_source_choice {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d = Classical.choose (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d)) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap
  rfl

end Wiener.Resolutivity.Obstacle
end

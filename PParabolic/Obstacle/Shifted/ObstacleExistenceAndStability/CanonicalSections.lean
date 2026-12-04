/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability.CanonicalValueAndGradientMaps
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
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
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps d) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c30_c11_canonical_maps PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · exact (Classical.choose_spec (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d))).1
  · exact (Classical.choose_spec (Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d))).2.1



end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Existence.Rothe.EulerUniformGradient
import PParabolic.Existence.Rothe.Legacy.EulerScheme
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGradientGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGradientGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)

/-- The gradient component is bounded by the graph norm uniformly over the data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.eulerUniformGradientMap_pointwise {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (v : d.V) :
    ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v‖ ≤ ‖v‖ := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply]
  have hgrad : ‖v.val.fst.val.snd‖ ≤ ‖v.val.fst‖ := WithLp.norm_snd_le _ v.val.fst.val
  have hvnorm : ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  rw [hvnorm]
  linarith only [hgrad, norm_nonneg v.val.snd]

end Wiener.Resolutivity.Obstacle
end

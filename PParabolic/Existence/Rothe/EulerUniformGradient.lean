/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerScheme
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform graph-norm control of the generic spatial gradient. -/

@[expose] public section
noncomputable section

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- The gradient component is bounded by the graph norm. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformGradientMap_pointwise {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (v : d.V) :
    ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ ≤ ‖v‖ := by
  rw [PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply]
  have hgrad : ‖v.val.fst.val.snd‖ ≤ ‖v.val.fst‖ :=
    WithLp.norm_snd_le _ v.val.fst.val
  have hvnorm : ‖v‖ = ‖v.val.fst‖ + ‖v.val.snd‖ :=
    PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v
  rw [hvnorm]
  linarith only [hgrad, norm_nonneg v.val.snd]

end Wiener.Existence.Rothe
end

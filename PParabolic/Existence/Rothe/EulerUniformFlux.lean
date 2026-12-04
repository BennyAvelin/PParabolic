/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.TimeFlux
public import PParabolic.Existence.Rothe.TimeFluxEstimates
public import PParabolic.Existence.Rothe.EulerCellContinuity
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform growth of the generic source flux. -/

@[expose] public section
noncomputable section
namespace Wiener.Existence.Rothe

/-- Structural field growth gives one graph-space flux bound at every common time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformSourceFluxGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V),
      ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime d t ht v‖ ≤ K * (1 + ‖v‖ ^ (p.val - 1)) :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerCommonFluxAtTime_uniform_growth d

end Wiener.Existence.Rothe
end

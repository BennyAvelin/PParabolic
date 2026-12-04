/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellContinuity
public import PParabolic.Existence.Rothe.EulerUniformFlux
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Uniform structural growth bounds for the generic Euler operator. -/

@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Existence.Rothe

/-- The structural flux and coefficient bounds give one graph growth bound for
all common good times of fixed evolution data. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformCommonOperatorGrowth {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
      ∀ v : d.V, ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤
        M * (1 + ‖v‖ ^ (p.val - 1)) := by
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth d epsilon he

end Wiener.Existence.Rothe
end

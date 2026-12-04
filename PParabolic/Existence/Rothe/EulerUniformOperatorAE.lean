/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformOperator
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Almost-every-time operator bounds for the generic evolution data. -/

@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Existence.Rothe

/-- The fixed-data operator growth estimate holds for almost every source time. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformOperatorAE {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d, ∀ v : d.V,
        ‖PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v‖ ≤
          M * (1 + ‖v‖ ^ (p.val - 1)) := by
  obtain ⟨M, hM, hbound⟩ := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_uniform_growth d epsilon he
  exact ⟨M, hM, hbound⟩

end Wiener.Existence.Rothe
end

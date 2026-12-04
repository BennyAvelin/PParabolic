/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section

namespace Wiener.Resolutivity.Dirichlet

/-- A real continuous dual is a real normed space for time integration. -/
instance _root_.PParabolic.Analysis.Internal.Resolutivity.Dirichlet.dd51_sourceDualNormedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E) (F := ℝ) (𝕜' := ℝ)

end Wiener.Resolutivity.Dirichlet
end

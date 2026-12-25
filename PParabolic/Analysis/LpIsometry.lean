/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener


/-! Pointwise lifting of an explicit real linear isometry to actual Lp classes. -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Wiener

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal pointwise composition map on Lp, with exact norm preservation.
No finiteness, completeness, separability or surjectivity assumption is needed. -/
def _root_.PParabolic.Analysis.Internal.lpLinearIsometry (e : E →ₗᵢ[ℝ] F) (p : ENNReal) (μ : Measure α) [Fact (1 ≤ p)] :
    Lp E p μ →ₗᵢ[ℝ] Lp F p μ :=
  { e.toContinuousLinearMap.compLpₗ p μ with
    norm_map' := by
      intro f
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      filter_upwards [e.toContinuousLinearMap.coeFn_compLp f] with x hx
      change ‖(e.toContinuousLinearMap.compLp f) x‖ = ‖f x‖
      rw [hx]
      exact e.norm_map (f x) }

/-- The lift acts by the given isometry almost everywhere. -/
theorem _root_.PParabolic.Analysis.Internal.lpLinearIsometry_ae (e : E →ₗᵢ[ℝ] F) (p : ENNReal) (μ : Measure α)
    [Fact (1 ≤ p)] (f : Lp E p μ) :
    PParabolic.Analysis.Internal.lpLinearIsometry e p μ f =ᵐ[μ] fun x => e (f x) :=
  e.toContinuousLinearMap.coeFn_compLp f

end Wiener

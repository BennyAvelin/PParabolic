/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- Algebra for the two time pairings with opposite splice tests. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_time_pair_sum {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α}
    (F₀ F₁ : α → StrongDual ℝ X) (g₀ g₁ : α → X)
    (hneg : g₀ =ᵐ[μ] fun x => -g₁ x)
    (hI₀ : Integrable (fun x => F₀ x (g₁ x)) μ)
    (hI₁ : Integrable (fun x => F₁ x (g₀ x)) μ) :
    (∫ x, F₀ x (g₁ x) ∂μ) + ∫ x, F₁ x (g₀ x) ∂μ =
      -(∫ x, (F₁ x-F₀ x) (g₁ x) ∂μ) := by
  have hpoint : (fun x => F₀ x (g₁ x) + F₁ x (g₀ x)) =ᵐ[μ]
      fun x => -((F₁ x-F₀ x) (g₁ x)) := by
    filter_upwards [hneg] with x hx
    rw [hx]
    simp only [map_neg, sub_apply]
    ring
  calc
    _ = ∫ x, (F₀ x (g₁ x) + F₁ x (g₀ x)) ∂μ := (integral_add hI₀ hI₁).symm
    _ = ∫ x, -((F₁ x-F₀ x) (g₁ x)) ∂μ := integral_congr_ae hpoint
    _ = -(∫ x, (F₁ x-F₀ x) (g₁ x) ∂μ) := by rw [integral_neg]

end Wiener.Resolutivity.Obstacle
end

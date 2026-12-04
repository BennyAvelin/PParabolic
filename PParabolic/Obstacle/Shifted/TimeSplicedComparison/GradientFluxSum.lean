/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
public import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.CutoffValueAndGradientProducts
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.FluxCalculation
import PParabolic.Obstacle.Shifted.TimeSplicedComparison.GradientCutDifference
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolUniqueValueCuts
import PParabolic.Obstacle.Shifted.UniformTerminalEnergy.ProductRestrictions
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Wiener
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21CompositionXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_gradient_flux_sum {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u₀ u₁ : d.X) (F₀ F₁ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF₀ : MemLp F₀ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hF₁ : MemLp F₁ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
    let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
    let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₀-u₁) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
    Integrable (fun y => inner ℝ (F₀ y) (G z₀ y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    Integrable (fun y => inner ℝ (F₁ y) (G z₁ y)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    ((∫ y, inner ℝ (F₀ y) (G z₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      (∫ y, inner ℝ (F₁ y) (G z₁ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      -(∫ y, (if y.2 ∈ Set.Ioc (0 : ℝ) s.val then
        inner ℝ (F₀ y-F₁ y) (G u₀ y-G u₁ y) else 0) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
  let z₀ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₁-u₀) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  let z₁ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c20RestrictedTest d (u₀-u₁) (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) s
  have hg₀ := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_gradient_cut_difference n p d G hG u₁ u₀ s
  have hg₁ := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_gradient_cut_difference n p d G hG u₀ u₁ s
  exact @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c21_product_flux_sum n p d F₀ F₁ hF₀ hF₁ (G u₀) (G u₁) (G z₀) (G z₁) s hg₀ hg₁
end Wiener.Resolutivity.Obstacle
end

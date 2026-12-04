/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheMintySourceActual
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheProductRepresentatives
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.ProductEquation
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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
attribute [local irreducible] PParabolic.MixedGraph PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqAllGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqAllGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqAllDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqAllDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
/-- The equation for all tests uses one fixed pair of joint maps. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_equation_product_all {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (u : d.X) (f b : d.XStar)
    (B : d.X → d.XStar) (hB : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C7RotheMintySourceActual d epsilon he B)
    (hbu : b = B u)
    (hfb : f + b = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) :
    ∃ (V : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        V w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) ∧
      (∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) ∧
      (∀ w : d.X,
        (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G u y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V u y - d.psiExtension y) * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
          ∫ y, d.q y * V w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let hh := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7Rothe_productRepresentatives n p d
  let V := Classical.choose hh
  let G := Classical.choose (Classical.choose_spec hh)
  have hv := (Classical.choose_spec (Classical.choose_spec hh)).1
  have hg := (Classical.choose_spec (Classical.choose_spec hh)).2
  refine ⟨V, G, hv, hg, ?_⟩
  intro w
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_equation_product d epsilon he u w f b B hB hbu hfb
    (V u) (V w) (G u) (G w) (hv u) (hv w) (hg u) (hg w)
end Wiener.Resolutivity.Obstacle
end

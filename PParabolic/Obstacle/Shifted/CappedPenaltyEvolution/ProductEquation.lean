/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.Balance
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.SourceQPairing
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheProductIntegrable
public import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheMintySourceActual
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheMintyProductPairing
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.ProductBalance
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.ProductPairSections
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EquationGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EquationGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EquationDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EquationDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d

private theorem pair_congr {A : Type} (F : A → A → ℝ) (B : ℝ → ℝ)
    (g h g' h' : A) (v w v' w' : ℝ)
    (hg : g = g') (hh : h = h') (hv : v = v') (hw : w = w') :
    F g h + B v * w = F g' h' + B v' * w' := by
  cases hg; cases hh; cases hv; cases hw; rfl

/-- The source balance and Minty identification imply the product-space equation with
one common choice of product representatives for the solution and test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_equation_product {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (u w : d.X) (f b : d.XStar)
    (B : d.X → d.XStar) (hB : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C7RotheMintySourceActual d epsilon he B)
    (hbu : b = B u)
    (hfb : f + b = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
    (V W : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G H : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      V (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.1 t) x)
    (hW : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      W (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.1 t) x)
    (hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      H (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x) :
    (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (H y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * W y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * W y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let R : PParabolic.Space n × ℝ → ℝ := fun y =>
    inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G y)) (H y) +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (V y - d.psiExtension y) * W y
  have hR : Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7Rothe_productIntegrable d epsilon he V W G H
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      R (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (u.1 t) (w.1 t) t x :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_product_pair_sections d epsilon u w V W G H hV hW hG hH
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_equation_product_balance d epsilon he u w f b B hB hbu hfb R hR hsec W hW

end Wiener.Resolutivity.Obstacle
end

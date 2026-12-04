/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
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
attribute [local irreducible] PParabolic.MixedGraph
private theorem pair_congr {A : Type} (F : A → A → ℝ) (B : ℝ → ℝ)
    (g h g' h' : A) (v w v' w' : ℝ)
    (hg : g = g') (hh : h = h') (hv : v = v') (hw : w = w') :
    F g h + B v * w = F g' h' + B v' * w' := by
  cases hg; cases hh; cases hv; cases hw; rfl
/-- The joint product formula restricts to the original Euler pairing. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_product_pair_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u w : d.X)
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
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (G (x,t))) (H (x,t)) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (V (x,t) - d.psiExtension (x,t)) * W (x,t) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (u.1 t) (w.1 t) t x := by
  filter_upwards [hV, hW, hG, hH] with t hv hw hg hh
  filter_upwards [hv, hw, hg, hh] with x hv hw hg hh
  exact Wiener.Resolutivity.Obstacle.pair_congr (fun g h => inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) g) h)
      (fun v => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t) (v - d.psiExtension (x,t)))
      _ _ _ _ _ _ _ _ hg hh hv hw
end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheMintySourceActual
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.RotheMintyProductPairing
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.Balance
import PParabolic.Obstacle.Shifted.CappedPenaltyEvolution.SourceQPairing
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqBalanceGraphAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqBalanceGraphSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqBalanceDualAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7EqBalanceDualSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
/-- Substitute the identified source operator and forcing into the limit balance. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_equation_product_balance {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (u w : d.X) (f b : d.XStar)
    (B : d.X → d.XStar) (hB : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C7RotheMintySourceActual d epsilon he B)
    (hbu : b = B u)
    (hfb : f + b = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d))
    (R : PParabolic.Space n × ℝ → ℝ) (hR : Integrable R (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      R (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon (u.1 t) (w.1 t) t x)
    (W : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hW : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      W (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x) :
    (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, R y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * W y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  have hOp : (∫ t, b.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ y, R y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    calc
      _ = ∫ t, (B u).1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
        congrArg (fun z : d.XStar => ∫ t, z.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) hbu
      _ = _ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7RotheMintySourceActual_productPairing d epsilon he B hB u w R hR hsec
  have hq := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7_source_q_pairing_product d w W hW
  have hbal := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataEuler_source_dual_time_identity d f b hfb w
  exact (congrArg (fun z : ℝ => (∫ t, f.1 t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z)
    hOp.symm).trans (hbal.trans hq)
end Wiener.Resolutivity.Obstacle
end

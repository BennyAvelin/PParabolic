/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.LegacyBridge
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local irreducible] PParabolic.MixedGraph
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXAddCommMonoid PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyXStarModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11LegacyExplicitStarTopology

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_C7_source_body {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d epsilon u du U) :
    ContinuousOn (U) (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) (u) y)) ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (u) y-d.psiExtension y) * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at h
  exact h
end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C7_for_joint {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k)) :
    ∀ k, ContinuousOn (U k) (Set.Icc 0 d.T) ∧
      U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k) t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k) t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) (u k) y)) ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (u k) y - d.psiExtension y) * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  intro k
  have hC7k := hC7 k
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data at hC7k
  exact hC7k

end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointLimitFacts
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_conclusion_of_fields {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (hStrict : StrictMono sigma)
    (hFacts : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts d u du xi mu
      uLimit duLimit xiLimit muLimit sigma)
    (hStep2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep2Output d uLimit duLimit U sigma)
    (ULimit : ℝ → d.H)
    (hTraceFields : ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U (sigma k) t)) atTop (𝓝 (L (ULimit t)))))
    (hResults :
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d uLimit y ≥ d.psiExtension y) ∧
      (∀ w : d.X,
        (∫ t, duLimit t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ ((xiLimit : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y)
            (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + ((muLimit : PParabolic.Space n × ℝ → ℝ) y)) *
            PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion d u du U xi mu := by
  have hMaps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_mapFacts d
  have hStep1 := Eq.mp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentI_jointFacts_def d u du xi mu
    uLimit duLimit xiLimit muLimit sigma) hFacts
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDConclusion
  exact ⟨hMaps.1, hMaps.2, uLimit, duLimit, xiLimit, muLimit, sigma,
    hStrict, hStep1.1, hStep1.2.1, hStep1.2.2.1, hStep1.2.2.2.1,
    ULimit, hTraceFields.1, hTraceFields.2.1, hTraceFields.2.2.1, hTraceFields.2.2.2,
    hStep2.1, hResults.1, hStep1.2.2.2.2, hResults.2⟩

end Wiener.Resolutivity.Obstacle
end

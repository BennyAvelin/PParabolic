/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointLimitFacts
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.EvolutionForJointRepresentatives
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Joint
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

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_joint_core {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (hWeak : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1JointFacts d u du xi mu
      uLimit duLimit xiLimit muLimit sigma)
    (hXi : ∀ k, (xi (sigma k) : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u (sigma k)) y))
    (hMu : ∀ k, (mu (sigma k) : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u (sigma k)) y - d.psiExtension y))
    (hStep2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDJointStep2Input d uLimit duLimit (fun k => U (sigma k)))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k)
      (u (sigma k)) (du (sigma k)) (U (sigma k)))
    (hC9 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9Step1Output d (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d) epsilon (fun j => u (sigma j)) k) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d uLimit y ≥ d.psiExtension y) ∧
    (∀ w : d.X,
      (∫ t, duLimit t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ ((xiLimit : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + ((muLimit : PParabolic.Space n × ℝ → ℝ) y)) *
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hFacts := Eq.mp (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentI_jointFacts_def d u du xi mu
    uLimit duLimit xiLimit muLimit sigma) hWeak
  have hC7Raw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_C7_for_joint d epsilon
    (fun k => u (sigma k)) (fun k => du (sigma k)) (fun k => U (sigma k)) hC7
  have hJoint := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_joint d
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_value_sections d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_gradient_sections d)
    epsilon hepsilon hepsilon_zero
    (fun k => u (sigma k)) (fun k => du (sigma k)) (fun k => U (sigma k))
    (fun k => xi (sigma k)) (fun k => mu (sigma k))
    uLimit duLimit xiLimit muLimit d.q xiLimit muLimit
    (fun w => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w) (fun w => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w)
    (Filter.Eventually.of_forall (fun _ => rfl))
    (Filter.Eventually.of_forall (fun _ => rfl))
    (Filter.Eventually.of_forall (fun _ => rfl))
    (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    hFacts hXi hMu hStep2 hC7Raw (fun k _ => hC9 k)
  exact ⟨hJoint.2.1, hJoint.2.2.2⟩

end Wiener.Resolutivity.Obstacle
end

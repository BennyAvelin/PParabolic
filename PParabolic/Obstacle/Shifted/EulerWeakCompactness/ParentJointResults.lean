/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.StepOneGrouped
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Joint
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointObstacleBarrier
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.WeakStarConversion
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.UniformPenaltyEstimates
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentTypesProjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentCanonicalMaps
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentSourceEnergy
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ObstacleLevelTestingData
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ApproximationPathStatement
public import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointLimitFacts
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.EvolutionForJointRepresentatives
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.ParentJointCore
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Composition of the source-data limit statements. -/

@[expose] public section
noncomputable section

namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XModule PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedAddCommGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarNormedSpace PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentF_XStarModule

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_jointResults {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uLimit : d.X) (duLimit : d.XStar)
    (xiLimit : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (muLimit : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (sigma : ℕ → ℕ)
    (R : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (hR : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualLpFacts d R)
    (hBody : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep1Body d u du xi mu R
      uLimit duLimit xiLimit muLimit sigma)
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d (u k) y))
    (hMu : ∀ k, (mu k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d (u k) y - d.psiExtension y))
    (hStep2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDStep2Output d uLimit duLimit U sigma)
    (ULimit : ℝ → d.H)
    (hTraceFields : ContinuousOn ULimit (Set.Icc 0 d.T) ∧ ULimit 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ULimit t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U (sigma k) t)) atTop (𝓝 (L (ULimit t)))))
    (hC7 : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilon k) (u k) (du k) (U k)) :
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d uLimit y ≥ d.psiExtension y) ∧
    (∀ w : d.X,
      (∫ t, duLimit t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ ((xiLimit : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + ((muLimit : PParabolic.Space n × ℝ → ℝ) y)) *
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hStrictMono := hBody.1
  have hStep1Folded := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentI_jointFacts d u du xi mu
    uLimit duLimit xiLimit muLimit sigma R hR hBody
  let P := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Pmap d
  let G := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_Gmap d
  have hMaps := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_mapFacts d
  unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDMapFacts at hMaps
  have hP := hMaps.1
  have hG := hMaps.2
  let epsilonSeq : ℕ → ℝ := fun k => epsilon (sigma k)
  let uSeq : ℕ → d.X := fun k => u (sigma k)
  let duSeq : ℕ → d.XStar := fun k => du (sigma k)
  let USeq : ℕ → ℝ → d.H := fun k => U (sigma k)
  let xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    fun k => xi (sigma k)
  let muSeq : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun k => mu (sigma k)
  have hEpsilonSeqPos : ∀ k, 0 < epsilonSeq k := fun k => hepsilon (sigma k)
  have hEpsilonSeqZero : Tendsto epsilonSeq atTop (𝓝 0) := by
    apply hepsilon_zero.comp
    exact hStrictMono.tendsto_atTop
  have hC7Seq : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_parent_C7Data d (epsilonSeq k)
      (uSeq k) (duSeq k) (USeq k) := by
    intro k
    exact hC7 (sigma k)
  have hXiSeq : ∀ k,
      (xiSeq k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uSeq k) y) := by
    intro k
    exact hXi (sigma k)
  have hMuSeq : ∀ k,
      (muSeq k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilonSeq k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (uSeq k) y - d.psiExtension y) := by
    intro k
    exact hMu (sigma k)
  have hC9Both := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentE_makeC9Step1 d epsilonSeq hEpsilonSeqPos
    uSeq duSeq USeq hC7Seq
  have hC9Seq : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9Step1Output d P G epsilonSeq uSeq k :=
    fun k => (hC9Both k).1
  have hC9Barrier : ∀ k, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentD_C9BarrierOutput d P G epsilonSeq uSeq k :=
    fun k => (hC9Both k).2
  have hDerivative := hStep2.1
  have hULimitCont := hTraceFields.1
  have hULimitZero := hTraceFields.2.1
  have hULimitRep := hTraceFields.2.2.1
  have hWeakTrace := hTraceFields.2.2.2
  have hStep2ForJoint :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11ParentDJointStep2Input d uLimit duLimit USeq :=
    ⟨ULimit, hULimitCont, hULimitZero, hULimitRep, hWeakTrace, hDerivative⟩
  have hBarrierFromSupport :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_step3_barrier_joint d P G hP hG epsilonSeq hEpsilonSeqPos uSeq hC9Barrier
  have hResults := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11Parent_joint_core d epsilonSeq hEpsilonSeqPos hEpsilonSeqZero
    u du U xi mu uLimit duLimit xiLimit muLimit sigma hStep1Folded
    hXiSeq hMuSeq hStep2ForJoint hC7Seq hC9Seq
  have _hSupportAndJointBarrier := hBarrierFromSupport
  exact hResults

end Wiener.Resolutivity.Obstacle
end

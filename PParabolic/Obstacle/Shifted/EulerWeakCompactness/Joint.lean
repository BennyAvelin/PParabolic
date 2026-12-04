/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
import PParabolic.Existence.Rothe.Legacy.EulerOperator
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.LocallyConvex.Separation
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.PreservationOfObstacleBarrier
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointLimitEquation
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.UniqueApproximateRepresentatives
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.JointObstacleBarrier
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Preserve the source obstacle and pass the same variational equation. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11JointCDataXStarNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11JointCDataXStarNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))) ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11JointCDataXStarModule
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ
    (Lp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11JointCDataXStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11JointCDataXStarNormedSpace d)


private abbrev c11JointC7Input {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)) (Uk : ℕ → ℝ → d.H) : Prop :=
  ∀ k, ContinuousOn (Uk k) (Set.Icc 0 d.T) ∧ Uk k 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Uk k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duk k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (uk k) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ w : d.X,
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (uk k) y - d.psiExtension y) * P w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)


private theorem c11Joint_c7_operator_congr {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P P' : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G G' : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)) (Uk : ℕ → ℝ → d.H)
    (hP : P = P') (hG : G = G')
    (h : c11JointC7Input d P G epsilon uk duk Uk) :
    c11JointC7Input d P' G' epsilon uk duk Uk := by
  intro k
  simpa only [hP, hG] using h k

private theorem c11Joint_operator_rep_congr {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Type*} {r : ℝ≥0∞}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup (Lp F r μ)] [NormedSpace ℝ (Lp F r μ)]
    [TopologicalSpace (Lp F r μ)]
    (L L' : A →L[ℝ] Lp F r μ)
    (hLL' : L = L') (f : A → α → F)
    (hrep : ∀ a, (L a : α → F) =ᵐ[μ] f a) :
    ∀ a, (L' a : α → F) =ᵐ[μ] f a := by
  intro a
  have ha : L' a = L a := congrArg (fun T => T a) hLL'.symm
  rw [ha]
  exact hrep a

/-- Joint-map limit statement with the full source-data hypotheses. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_joint
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Uk : ℕ → ℝ → d.H)
    (xi_k : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu_k : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X)
    (du : Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (qFun : PParabolic.Space n × ℝ → ℝ)
    (xiFun : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (muFun : PParabolic.Space n × ℝ → ℝ)
    (Pfun : d.X → PParabolic.Space n × ℝ → ℝ)
    (Gfun : d.X → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hqFun : qFun =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ))
    (hxiFun : (xi : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] xiFun)
    (hmuFun : (mu : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] muFun)
    (hPfun : ∀ w, (P w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Pfun w)
    (hGfun : ∀ w, (G w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] Gfun w)
    (hC11Step1 :
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun k => L (uk k)) atTop (𝓝 (L u))) ∧
      (∀ L : StrongDual ℝ
          (Lp (StrongDual ℝ
            (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
            (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L (duk k)) atTop (𝓝 (L du))) ∧
      (∀ L : StrongDual ℝ
          (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi_k k)) atTop (𝓝 (L xi))) ∧
      (∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
        Tendsto (fun k => ∫ y, mu_k k y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, muFun y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ muFun y ∧ muFun y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y))
    (hxi : ∀ k, (xi_k k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gfun (uk k) y))
    (hmu : ∀ k, (mu_k k : PParabolic.Space n × ℝ → ℝ) =ᵐ[
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (Pfun (uk k) y - d.psiExtension y))

    /- Hypotheses for the source-data conclusion, instantiated at the same limit `u`.
The continuous path is identified with u's evolution-graph time representative. -/
    (hC11Step2_staged_actual_limit : (
  ∃ U : ℝ → d.H,
    ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
      Tendsto (fun k => L (Uk k t)) atTop (𝓝 (L (U t)))) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
)) :
(let C11C7At : ℕ → Prop := fun k => (
ContinuousOn (Uk k) (Set.Icc 0 d.T) ∧ Uk k 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    Uk k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t) ∧
  (∀ (w : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, duk k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          d.T (uk k) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
  (∀ w : d.X,
    (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, (inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (uk k) y - d.psiExtension y) * P w y)
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
);
    let C11C7Family : Prop := ∀ k, C11C7At k;
    ∀ (_hC11Step3_C7Family : C11C7Family),
      ∀ (_hC9Step1_staged_C_C9_step1 :
        ∀ k, C11C7At k → (
∃ v : d.X, ∃ V : ℝ → d.H,
  ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
  (∀ t, 0 ≤ t → t ≤ d.T →
    ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    P v y = max (d.psiExtension y - P (uk k) y - epsilon k) 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    P v y > 0 →
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (uk k) y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    G v y =
      if P v y > 0 then
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y
      else 0) ∧
  (∀ t, 0 ≤ t → t ≤ d.T →
    (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          if P v y > 0 then
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y)
          else 0 ∂volume =
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)
      )),
      (
(∀ k, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P (uk k) y ≥ d.psiExtension y - epsilon k) ∧
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P u y ≥ d.psiExtension y) ∧
    (∀ g : PParabolic.Space n × ℝ → ℝ, MemLp g p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      0 ≤ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g →
      0 ≤ ∫ y, g y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ w : d.X,
      (∫ t, du t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xiFun y) (Gfun w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (qFun y + muFun y) * Pfun w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      )) := by
  refine fun hC7 hC9Step1_staged => ?_
  rcases hC11Step1 with ⟨hStep1U, hStep1Du, hStep1Xi, hStep1Mu, _hMuOrder⟩
  have _hStep2 := hC11Step2_staged_actual_limit
  have hC10Maps : ∃ (P10 : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (G10 : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      P = P10 ∧ G = G10 :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_c10_unique_representatives d P G hP hG
  obtain ⟨P10, G10, hP10, hG10⟩ := hC10Maps
  have hC7Alias : Wiener.Resolutivity.Obstacle.c11JointC7Input d P G epsilon uk duk Uk := hC7
  have hC710 := Wiener.Resolutivity.Obstacle.c11Joint_c7_operator_congr d P P10 G G10 epsilon uk duk Uk
    hP10 hG10 hC7Alias
  have hPfun10 := Wiener.Resolutivity.Obstacle.c11Joint_operator_rep_congr P P10 hP10 Pfun hPfun
  have hGfun10 := Wiener.Resolutivity.Obstacle.c11Joint_operator_rep_congr G G10 hG10 Gfun hGfun
  have hBarrier := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_step3_barrier_joint d P G hP hG epsilon hepsilon uk
    (fun k => by
      let hFirst := hC9Step1_staged k (hC7 k)
      let v : d.X := Classical.choose hFirst
      have hSecond := Classical.choose_spec hFirst
      let V : ℝ → d.H := Classical.choose hSecond
      have hFields := Classical.choose_spec hSecond
      have hVtime := hFields.2.2.1
      have hVvalue := hFields.2.2.2.2.1
      have hEnergy := hFields.2.2.2.2.2.2.2
      exact ⟨v, V, hFields.1, hFields.2.1, hVtime, hVvalue, hEnergy⟩)
  have hWeakValue : ∀ L : StrongDual ℝ (Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (P (uk k))) atTop (𝓝 (L (P u))) := by
    intro L
    exact hStep1U (L.comp P)
  have hObstacle := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_obstacle_of_weak_values d
    (fun k => P (uk k)) (P u) epsilon hepsilon_zero hWeakValue hBarrier
  have hPairing : ∀ g : PParabolic.Space n × ℝ → ℝ,
      MemLp g p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →
      0 ≤ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g →
      0 ≤ ∫ y, g y * (P u y - d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    intro g hg hg0
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_obstacle_pairing_nonnegative d P u g hg hg0 hObstacle
  have hJoint := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_joint_equation d P10 G10 epsilon hepsilon uk duk
    qFun Pfun Gfun hqFun hPfun10 hGfun10
    (fun k w => (hC710 k).2.2.2.2 w)
  exact ⟨hBarrier, hObstacle, hPairing,
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_step3_limit_equation d P G epsilon hepsilon uk duk xi_k mu_k
      du xi mu qFun xiFun muFun Pfun Gfun hqFun hxiFun hmuFun hPfun hGfun
      hStep1Du hStep1Xi hStep1Mu hxi hmu hJoint⟩

end Wiener.Resolutivity.Obstacle

end

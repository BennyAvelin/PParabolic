/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import Mathlib.Tactic
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.Analysis.LpDuality.Representation
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.ENNReal.Holder
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.InnerProductSpace.Dual
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC12Step2XAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXSpace d)

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance ℝ
    (inferInstance : NormedField ℝ) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXStarSpace d)

private abbrev cDataC12Step2C7At
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)  (k : ℕ) : Prop :=
  ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y-d.psiExtension y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private abbrev cDataC12Step2C7
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H) : Prop :=
  ∀ k, ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y-d.psiExtension y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private abbrev cDataC12Step2C9Output
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X)
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ k,
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y-epsilon k ≤ P (u k) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho k y ∧ rho k y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          rho k y * (P (u k) y-d.psiExtension y) ∧
        rho k y * (P (u k) y-d.psiExtension y) ≤ 0)

private abbrev cDataC12Step2C9
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (du : ℕ → d.XStar)
    (U : ℕ → ℝ → d.H) (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ k, 0 < epsilon k →
    ((rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y))) →
    cDataC12Step2C7At d P G epsilon u du U k →
    (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y-epsilon k ≤ P (u k) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho k y ∧ rho k y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          rho k y * (P (u k) y-d.psiExtension y) ∧
        rho k y * (P (u k) y-d.psiExtension y) ≤ 0)

private abbrev cDataC12Step2C11
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    : Prop :=
  (∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L (du k)) atTop (𝓝 (L du₀))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi k)) atTop (𝓝 (L xi₀))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, rho k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U k t)) atTop (𝓝 (L (U₀ t)))) ∧
      ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ w : d.X,
        (∫ t, du₀.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (xi₀ y) (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private abbrev cDataC12Step2Result
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    : Prop :=
  (∀ k, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
        rho k y * (P (u k) y-d.psiExtension y) ∧
      rho k y * (P (u k) y-d.psiExtension y) ≤ 0) ∧
    (∀ k, (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
          (G (u k-u₀) y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (u k) y-d.psiExtension y) * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ k, (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U k d.T-U₀ d.T‖ ^ 2 +
        ∫ t, du₀.val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    Tendsto (fun k => ∫ t, du₀.val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
      atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ y, d.q y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0) ∧
    (∀ k, (∫ y, rho k y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, rho k y * (P (u k) y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      (∫ y, rho k y * (P u₀ y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, rho k y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖U₀ d.T‖ ^ 2 ≤ ‖U k d.T‖ ^ 2 + ε) ∧
    ‖U₀ d.T‖ ^ 2 ≤ Filter.liminf (fun k => ‖U k d.T‖ ^ 2) atTop ∧
    Filter.limsup (fun k => ∫ y, inner ℝ (xi k y)
      (G (u k) y-G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0

private theorem cData_C12_step2_compose
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ)
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hepsilon : ∀ k, 0 < epsilon k)
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
    (hRho : ∀ k, (rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)))
    (hC7 : cDataC12Step2C7 d P G epsilon u du U)
    (hC9 : cDataC12Step2C9 d P G epsilon u du U rho)
    (hC11 : cDataC12Step2C11 d P G u du U xi rho u₀ du₀ U₀ xi₀ rho₀) :
    cDataC12Step2Result d P G epsilon u du U xi rho u₀ du₀ U₀ := by
  have h9actual : cDataC12Step2C9Output d P epsilon u rho := by
    intro k
    exact hC9 k (hepsilon k) (hRho k) (hC7 k)
  rcases hC11 with ⟨hWu, _hWdu, hWxi, _hWrho, hWH, hU₀c, hU₀z, hU₀ae,
    hU₀weak, hobs, _hRho₀, _hLimit⟩
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have hPsi : MemLp d.psiExtension ∞ μ :=
    d.psiExtension_smooth.continuous.memLp_top_of_hasCompactSupport d.psiExtension_compact μ
  have hPen : ∀ k,
      (∫ y, rho k y * P (u k-u₀) y ∂μ) =
        (∫ y, rho k y * (P (u k) y-d.psiExtension y) ∂μ) -
          (∫ y, rho k y * (P u₀ y-d.psiExtension y) ∂μ) ∧
      (∫ y, rho k y * P (u k-u₀) y ∂μ) ≤ 0 := by
    intro k
    have hp : ∀ᵐ y ∂μ, 0 ≤ rho k y := (h9actual k).2.mono fun _ hy => hy.1
    have hprod : ∀ᵐ y ∂μ, rho k y * (P (u k) y-d.psiExtension y) ≤ 0 :=
      (h9actual k).2.mono fun _ hy => hy.2.2.2
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_penalty_on_map_top μ p P (u k) u₀ (rho k)
      d.psiExtension hPsi hp hprod hobs
  have hExpand : ∀ k,
      (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        (1 / 2 : ℝ) * ‖U k d.T-U₀ d.T‖ ^ 2 +
          ∫ t, du₀.val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    intro k
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_difference_expansion d (u k) u₀ (du k) du₀ (U k) U₀
      (hC7 k).1 hU₀c (hC7 k).2.1 hU₀z (hC7 k).2.2.1 hU₀ae
      (hC7 k).2.2.2.1 hU₀weak
  have hCross := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_derivative_pairing_tendsto d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    p d.T u₀ du₀ u hWu
  have hQ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_source_q_tendsto d P u₀ u hWu
  have hTest : ∀ k,
      (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀)) -
        (∫ y, rho k y * P (u k-u₀) y ∂μ) =
      ∫ y, d.q y * P (u k-u₀) y ∂μ := by
    intro k
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_source_test_equation_top μ p (xi k) (G (u k-u₀))
      (rho k) (P (u k-u₀))
      (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
      (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)) (hXi k) (hRho k)
      (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
      (∫ y, d.q y * P (u k-u₀) y ∂μ) ((hC7 k).2.2.2.2 (u k-u₀))
  obtain ⟨Cu, hCu, huBound⟩ := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded d.X
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXSpace d) u u₀ hWu
  obtain ⟨Cx, _hCx, hxiBound⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded xi xi₀ hWxi
  let C := max Cu Cx
  have hC : 0 ≤ C := hCu.trans (le_max_left _ _)
  have hu : ∀ᶠ k in atTop,
      @Norm.norm d.X (@NormedAddCommGroup.toNorm d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d)) (u k) ≤ C :=
    Eventually.of_forall fun k => (huBound k).trans (le_max_left _ _)
  have hxi : ∀ᶠ k in atTop, ‖xi k‖ ≤ C :=
    Eventually.of_forall fun k => (hxiBound k).trans (le_max_right _ _)
  let D : ℕ → ℝ := fun k => ∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let E : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖U k d.T-U₀ d.T‖ ^ 2
  let Q : ℕ → ℝ := fun k => ∫ y, d.q y * P (u k-u₀) y ∂μ
  let R : ℕ → ℝ := fun k => ∫ y, rho k y * P (u k-u₀) y ∂μ
  let A : ℕ → ℝ := fun k => ∫ t, du₀.val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T
  have hD : ∀ k, D k = E k + A k := hExpand
  have hE : ∀ k, 0 ≤ E k := fun k => mul_nonneg (by norm_num) (sq_nonneg _)
  have hR : ∀ k, R k ≤ 0 := fun k => (hPen k).2
  have hDiag := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_diagonal_limsup_from_test d.X (PParabolic.Space n × ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXSpace d) inferInstance n
    p μ G xi u u₀ C hC hxi hu D E Q R A hQ hCross hTest hD hE hR
  have hF (k : ℕ) : PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀)) =
      ∫ y, inner ℝ (xi k y) (G (u k) y-G u₀ y) ∂μ :=
    @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_flux_pair_map_sub d.X (PParabolic.Space n × ℝ)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXAdd d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s3MainXSpace d) inferInstance n
      μ p G (xi k) (u k) u₀
  have hFeq : (fun k => PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀))) =
      (fun k => ∫ y, inner ℝ (xi k y) (G (u k) y-G u₀ y) ∂μ) := funext hF
  have hlim : Filter.limsup (fun k => ∫ y, inner ℝ (xi k y)
      (G (u k) y-G u₀ y) ∂μ) atTop =
      Filter.limsup (fun k => PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀))) atTop :=
    congrArg (fun f : ℕ → ℝ => Filter.limsup f atTop) hFeq.symm
  have hWeakT := hWH d.T ⟨d.T_pos.le, le_rfl⟩
  have hEnd := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_endpoint_weak_lsc (fun k => U k d.T) (U₀ d.T) hWeakT
  obtain ⟨Ct, _hCt, htBound⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded (fun k => U k d.T) (U₀ d.T) hWeakT
  have hEndInf := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_endpoint_weak_liminf (fun k => U k d.T)
    (U₀ d.T) hWeakT Ct htBound
  refine ⟨?_, ?_, hExpand, hCross, hQ, hPen, hEnd, hEndInf, hlim.le.trans hDiag⟩
  · intro k
    exact (h9actual k).2.mono fun _ hy => ⟨hy.2.2.1, hy.2.2.2⟩
  · intro k
    exact (hC7 k).2.2.2.2 (u k-u₀)



/-- The tested penalized equations and their diagonal energy upper limit for the
fixed selected subsequence and its source representatives. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_diagonal_energy
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hPsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (_hGsource : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, G v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (du₀ : d.XStar) (U₀ : ℝ → d.H)
    (xi₀ : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho₀ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hXi : ∀ k, (xi k : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
    (hRho : ∀ k, (rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)))
    (hC7 : ∀ k, ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y-d.psiExtension y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC9 : ∀ k, 0 < epsilon k →
      ((rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (u k) y-d.psiExtension y))) →
      (ContinuousOn (U k) (Set.Icc 0 d.T) ∧ U k 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, (du k).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, (du k).val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y)) (G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (P (u k) y-d.psiExtension y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) →
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y-epsilon k ≤ P (u k) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho k y ∧ rho k y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          rho k y * (P (u k) y-d.psiExtension y) ∧
        rho k y * (P (u k) y-d.psiExtension y) ≤ 0))
    (hC11 :
      (∀ L : StrongDual ℝ d.X, Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) ∧
      (∀ L : StrongDual ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)),
        Tendsto (fun k => L (du k)) atTop (𝓝 (L du₀))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (xi k)) atTop (𝓝 (L xi₀))) ∧
      (∀ z : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, rho k y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop
          (𝓝 (∫ y, rho₀ y * z y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) d.T, ∀ L : StrongDual ℝ d.H,
        Tendsto (fun k => L (U k t)) atTop (𝓝 (L (U₀ t)))) ∧
      ContinuousOn U₀ (Set.Icc 0 d.T) ∧ U₀ 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U₀ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du₀.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
            (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₀ t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P u₀ y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ rho₀ y ∧ rho₀ y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ w : d.X,
        (∫ t, du₀.val t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          (∫ y, inner ℝ (xi₀ y) (G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
        ∫ y, (d.q y + rho₀ y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    (∀ k, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
        rho k y * (P (u k) y-d.psiExtension y) ∧
      rho k y * (P (u k) y-d.psiExtension y) ≤ 0) ∧
    (∀ k, (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
          (G (u k-u₀) y) +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (u k) y-d.psiExtension y) * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
    (∀ k, (∫ t, (du k).val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U k d.T-U₀ d.T‖ ^ 2 +
        ∫ t, du₀.val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    Tendsto (fun k => ∫ t, du₀.val t ((u k-u₀).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)
      atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ y, d.q y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0) ∧
    (∀ k, (∫ y, rho k y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, rho k y * (P (u k) y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) -
      (∫ y, rho k y * (P u₀ y-d.psiExtension y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∫ y, rho k y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ≤ 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖U₀ d.T‖ ^ 2 ≤ ‖U k d.T‖ ^ 2 + ε) ∧
    ‖U₀ d.T‖ ^ 2 ≤ Filter.liminf (fun k => ‖U k d.T‖ ^ 2) atTop ∧
    Filter.limsup (fun k => ∫ y, inner ℝ (xi k y)
      (G (u k) y-G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0 := by
  change Wiener.Resolutivity.Obstacle.cDataC12Step2Result d P G epsilon u du U xi rho u₀ du₀ U₀
  have h7 : Wiener.Resolutivity.Obstacle.cDataC12Step2C7 d P G epsilon u du U := hC7
  have h9 : Wiener.Resolutivity.Obstacle.cDataC12Step2C9 d P G epsilon u du U rho := hC9
  have h11 : Wiener.Resolutivity.Obstacle.cDataC12Step2C11 d P G u du U xi rho u₀ du₀ U₀ xi₀ rho₀ := hC11
  exact Wiener.Resolutivity.Obstacle.cData_C12_step2_compose d P G epsilon u du U xi rho u₀ du₀ U₀ xi₀ rho₀
    hepsilon hXi hRho h7 h9 h11

end Wiener.Resolutivity.Obstacle

end

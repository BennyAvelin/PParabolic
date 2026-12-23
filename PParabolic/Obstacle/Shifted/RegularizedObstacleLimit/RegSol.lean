/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolConstructorInputs
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219iXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219iDualModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedSpace d)

/-- The selected-sequence conclusions used to construct a regularized solution. -/
private def C14RegSolProviderC11Output {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) : Prop :=
(
      StrictMono lim.subseq ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun k => L (lim.uSeq k)) atTop (𝓝 (L lim.u))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun k => L (lim.duSeq k)) atTop (𝓝 (L lim.du))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (lim.xiSeq k)) atTop (𝓝 (L lim.xi))) ∧
      (∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, lim.muSeq k y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, lim.mu y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t (ht : t ∈ Set.Icc 0 d.T),
        ∀ L : StrongDual ℝ d.H,
          Tendsto (fun k => L (lim.USeq k ⟨t, ht.1, ht.2⟩)) atTop
            (𝓝 (L (lim.U ⟨t, ht.1, ht.2⟩)))) ∧
      (∀ k,
        ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (lim.uSeq k) :
            Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            lim.USeq k (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
      (((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u :
          Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T lim.u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, maps.P lim.u y ≥ d.psiExtension y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ v : d.X,
        (∫ t, (lim.du).1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (lim.xi y) (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))

private def selectedStepProvider {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (epsilon : ℕ → ℝ) (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ (_hP : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      maps.P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
      (_hG : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      maps.G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x)
      (_hepsilon : ∀ j, 0 < epsilon j)
      (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
      (_hSourceFlux : ∀ j, lim.xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y))
      (_hC7Source : ∀ j,
      ContinuousOn (lim.USource j) (Set.Icc 0 d.T) ∧ lim.USource j 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        lim.USource j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (lim.uSource j) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.duSource j t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (lim.uSource j) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, lim.duSource j t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y)) (maps.G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (maps.P (lim.uSource j) y - d.psiExtension y) * maps.P w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (_hSourceMu : ∀ j, lim.muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (maps.P (lim.uSource j) y - d.psiExtension y))
      (_hSelectedU : ∀ k, lim.uSeq k = lim.uSource (lim.subseq k))
      (_hSelectedDu : ∀ k, lim.duSeq k = lim.duSource (lim.subseq k))
      (_hSelectedMu : ∀ k, lim.muSeq k = lim.muSource (lim.subseq k))
      (_hSelectedPath : ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
      lim.USeq k t = lim.USource (lim.subseq k) t.val)
      (_hSelectedXi : ∀ k, lim.xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] lim.xiSource (lim.subseq k))
      (_hC11 : let C11Output : Prop := (
      StrictMono lim.subseq ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun k => L (lim.uSeq k)) atTop (𝓝 (L lim.u))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun k => L (lim.duSeq k)) atTop (𝓝 (L lim.du))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (lim.xiSeq k)) atTop (𝓝 (L lim.xi))) ∧
      (∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, lim.muSeq k y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, lim.mu y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t (ht : t ∈ Set.Icc 0 d.T),
        ∀ L : StrongDual ℝ d.H,
          Tendsto (fun k => L (lim.USeq k ⟨t, ht.1, ht.2⟩)) atTop
            (𝓝 (L (lim.U ⟨t, ht.1, ht.2⟩)))) ∧
      (∀ k,
        ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (lim.uSeq k) :
            Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            lim.USeq k (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
      (((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u :
          Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T lim.u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, maps.P lim.u y ≥ d.psiExtension y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ v : d.X,
        (∫ t, (lim.du).1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (lim.xi y) (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d));
      C11Output)
      (_hC12 : let C12Output : Prop := (
      (∀ k, g k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => lim.muSeq k y * (maps.P (lim.uSeq k) y - d.psiExtension y)) ∧
      (∀ k, ‖g k‖ ≤ epsilon (lim.subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      Tendsto (fun k => epsilon (lim.subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖g k‖) atTop (𝓝 0) ∧
      Filter.limsup
        (fun k => ((∫ y, inner ℝ (lim.xiSeq k y)
          (maps.G (lim.uSeq k) y - maps.G lim.u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d : ℝ) : EReal)) atTop ≤ 0);
      C12Output),
      (lim.xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))) ∧
      (∀ v : d.X,
        (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
            (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private def selectedC14Provider {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (epsilon : ℕ → ℝ) (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ (_hP : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      maps.P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.val t) x)
      (_hG : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      maps.G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.val t) x)
      (_hepsilon : ∀ j, 0 < epsilon j)
      (_hepsilon_zero : Tendsto epsilon atTop (𝓝 0))
      (_hSourceFlux : ∀ j, lim.xiSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y))
      (_hC7Source : ∀ j,
      ContinuousOn (lim.USource j) (Set.Icc 0 d.T) ∧ lim.USource j 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        lim.USource j t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (lim.uSource j) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.duSource j t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T (lim.uSource j) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ w : d.X,
        (∫ t, lim.duSource j t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, (inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G (lim.uSource j) y)) (maps.G w y) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
              (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
              (maps.P (lim.uSource j) y - d.psiExtension y) * maps.P w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, d.q y * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (_hSourceMu : ∀ j, lim.muSource j =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon j)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (maps.P (lim.uSource j) y - d.psiExtension y))
      (_hSelectedU : ∀ k, lim.uSeq k = lim.uSource (lim.subseq k))
      (_hSelectedDu : ∀ k, lim.duSeq k = lim.duSource (lim.subseq k))
      (_hSelectedMu : ∀ k, lim.muSeq k = lim.muSource (lim.subseq k))
      (_hSelectedPath : ∀ k (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T),
      lim.USeq k t = lim.USource (lim.subseq k) t.val)
      (_hSelectedXi : ∀ k, lim.xiSeq k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] lim.xiSource (lim.subseq k))
      (_hC11 : let C11Output : Prop := (
      StrictMono lim.subseq ∧
      (∀ L : StrongDual ℝ d.X,
        Tendsto (fun k => L (lim.uSeq k)) atTop (𝓝 (L lim.u))) ∧
      (∀ L : StrongDual ℝ d.XStar,
        Tendsto (fun k => L (lim.duSeq k)) atTop (𝓝 (L lim.du))) ∧
      (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
        Tendsto (fun k => L (lim.xiSeq k)) atTop (𝓝 (L lim.xi))) ∧
      (∀ g : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        Tendsto (fun k => ∫ y, lim.muSeq k y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
          atTop (𝓝 (∫ y, lim.mu y * g y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      (∀ t (ht : t ∈ Set.Icc 0 d.T),
        ∀ L : StrongDual ℝ d.H,
          Tendsto (fun k => L (lim.USeq k ⟨t, ht.1, ht.2⟩)) atTop
            (𝓝 (L (lim.U ⟨t, ht.1, ht.2⟩)))) ∧
      (∀ k,
        ((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (lim.uSeq k) :
            Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
          (fun t => if ht : t ∈ Set.Ioo 0 d.T then
            lim.USeq k (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
      (((PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u :
          Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        (fun t => if ht : t ∈ Set.Ioo 0 d.T then
          lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, lim.du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              d.T lim.u t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, maps.P lim.u y ≥ d.psiExtension y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ v : d.X,
        (∫ t, (lim.du).1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (lim.xi y) (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d));
      C11Output)
      (_hC12 : let C12Output : Prop := (
      (∀ k, g k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => lim.muSeq k y * (maps.P (lim.uSeq k) y - d.psiExtension y)) ∧
      (∀ k, ‖g k‖ ≤ epsilon (lim.subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
      Tendsto (fun k => epsilon (lim.subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖g k‖) atTop (𝓝 0) ∧
      Filter.limsup
        (fun k => ((∫ y, inner ℝ (lim.xiSeq k y)
          (maps.G (lim.uSeq k) y - maps.G lim.u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d : ℝ) : EReal)) atTop ≤ 0);
      C12Output)
      (_hStep1 :
      (lim.xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y)) ∧
      (∀ v : d.X,
        (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
            (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, maps.P lim.u y ≥ d.psiExtension y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ v : d.X,
        (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
            (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (lim.mu : PParabolic.Space n × ℝ → ℝ) *
        (fun y => maps.P lim.u y - d.psiExtension y) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          (fun _ => 0)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) : Prop :=
  (∃ U : ℝ → d.H,
    ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, lim.du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T lim.u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ maps.P lim.u y) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
  (∀ w : d.X,
    (∫ t, lim.du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
        (maps.G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + lim.mu y) * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    lim.mu y * (maps.P lim.u y - d.psiExtension y) = 0)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15ProviderOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) : Prop :=
  (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ maps.P v y) →
    (∫ t, lim.du t ((v - lim.u).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
        (maps.G (v - lim.u) y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d ≥
      ∫ y, d.q y * maps.P (v - lim.u) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ w : d.X,
    (∫ t, lim.du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
        (maps.G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + lim.mu y) * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    lim.mu y * (maps.P lim.u y - d.psiExtension y) = 0)

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.selectedC15Provider {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (_epsilon : ℕ → ℝ) (_g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  ∀ (_hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      maps.P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
      (_hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      maps.G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
      (_hC14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input d maps lim),
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15ProviderOutput d maps lim

/-- One fixed candidate for the full regularized solution and reaction data used by
the same-data uniqueness theorem. -/
abbrev _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (u : d.X) (du : d.XStar) (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : ℝ → d.H) : Prop :=
  ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) ∧
  (∀ (w : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ maps.P u y) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ mu y ∧ mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
  (∀ w : d.X,
    (∫ t, du t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G u y))
        (maps.G w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * maps.P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    mu y * (maps.P u y - d.psiExtension y) = 0)

/-- Two regularized solutions with the same data and the prescribed value and gradient maps
agree in their state, derivative, reaction and closed-time Hilbert path. -/
private abbrev C14RegSolUniqueProvider : Prop :=
  ∀ {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (_hP : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (_hG : ∀ w : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : Fin 2 → ℝ → d.H)
    (_hC14 : ∀ i : Fin 2,
      ContinuousOn (U i) (Set.Icc 0 d.T) ∧ U i 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        U i t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t) ∧
      (∀ (w : d.V) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo 0 d.T →
        (∫ t, du i t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u i) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
            deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ P (u i) y) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ mu i y ∧ mu i y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y) ∧
      (∀ w : d.X,
        (∫ t, du i t (w.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u i) y)) (G w y)
            ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
          ∫ y, (d.q y + mu i y) * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        mu i y * (P (u i) y - d.psiExtension y) = 0)),
    u 0 = u 1 ∧ du 0 = du 1 ∧ mu 0 = mu 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t

/-- Same-data regular-solution uniqueness specialized to the fixed maps and their
section identities. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolUniqueBridge {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (_sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) : Prop :=
  ∀ (u : Fin 2 → d.X) (du : Fin 2 → d.XStar)
    (mu : Fin 2 → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (U : Fin 2 → ℝ → d.H),
    (∀ i : Fin 2,
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14Witness d maps (u i) (du i) (mu i) (U i)) →
    u 0 = u 1 ∧ du 0 = du 1 ∧ mu 0 = mu 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) d.T, U 0 t = U 1 t

/-- Canonical regularized solution. The `selected` field carries
the same source equation source sequence and the complete selected body; `c14` and
`c15` are indexed by its exact base; `unique` is the same-data bridge for the
fixed maps in this package. -/
structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) where
  maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d
  sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps
  lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d
  ULimit : ℝ → d.H
  selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit
  base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d
  base_is_selected : base = selected.base
  c14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 d base
  c15 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15 d base c14
  unique : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolUniqueBridge d maps sections

structure _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14StageResult {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) {sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps}
    {lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d} {ULimit : ℝ → d.H}
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit) where
  c14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 d selected.base
  c15_input : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input d maps lim

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolTransportEquation {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (hBaseDu : base.objects.derivative = lim.du)
    (hBasePAt : ∀ w : d.X, base.maps.P w = maps.P w)
    (hBaseGAt : ∀ w : d.X, base.maps.G w = maps.G w)
    (hBaseGsol : base.maps.G base.objects.w = maps.G lim.u)
    (hSource : ∀ v : d.X,
      (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
          (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
      base.objects.derivative lim.mu := by
  constructor
  funext v
  change (∫ t, base.objects.derivative t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (base.maps.G base.objects.w y)) (base.maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
    ∫ y, (d.q y + lim.mu y) * base.maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  have hTime :
      (∫ t, base.objects.derivative t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact congrArg (fun z : d.XStar => z t (v.1 t)) hBaseDu
  have hFlux :
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (base.maps.G base.objects.w y)) (base.maps.G v y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (maps.G lim.u y)) (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    apply integral_congr_ae
    filter_upwards [] with y
    have hGsolY : base.maps.G base.objects.w y = maps.G lim.u y :=
      congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) hBaseGsol
    have hGvY : base.maps.G v y = maps.G v y :=
      congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y)
        (hBaseGAt v)
    have hShift : PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
        (base.maps.G base.objects.w y) =
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y) :=
      congrArg (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y) hGsolY
    calc
      _ = inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
            (base.maps.G v y) :=
        congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z (base.maps.G v y)) hShift
      _ = inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
            (maps.G v y) :=
        congrArg (fun z : PParabolic.HilbertVec n =>
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y)) z) hGvY
  have hRight :
      (∫ y, (d.q y + lim.mu y) * base.maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      (∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    apply integral_congr_ae
    filter_upwards [] with y
    have hPvY : base.maps.P v y = maps.P v y :=
      congrArg (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) (hBasePAt v)
    exact congrArg (fun z : ℝ => (d.q y + lim.mu y) * z) hPvY
  calc
    (∫ t, base.objects.derivative t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (base.maps.G base.objects.w y)) (base.maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
          (base.maps.G base.objects.w y)) (base.maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
        congrArg (fun x : ℝ => x +
          ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
            (base.maps.G base.objects.w y)) (base.maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) hTime
    _ = (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (maps.G lim.u y))
          (maps.G v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
        congrArg (fun x : ℝ =>
          (∫ t, lim.du t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + x) hFlux
    _ = (∫ y, (d.q y + lim.mu y) * maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        hSource v
    _ = (∫ y, (d.q y + lim.mu y) * base.maps.P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
        hRight.symm

def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolMakeC14 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d)
    (base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d)
    (hBaseLimits : base.c11Limits = lim)
    (hBaseUAt : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, base.objects.U t = lim.U t)
    (hBaseMaps : base.maps = maps)
    (hBaseW : base.objects.w = lim.u)
    (hInitial : lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
    (hObstacle : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, maps.P lim.u y ≥ d.psiExtension y)
    (hBounds : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      0 ≤ lim.mu y ∧ lim.mu y ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d y)
    (hEquation : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
      base.objects.derivative lim.mu)
    (hContact : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      lim.mu y * (maps.P lim.u y - d.psiExtension y) = 0) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 d base := {
      reaction := lim.mu
      reaction_is_selected_c11_limit :=
        (congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d => l.mu) hBaseLimits).symm
      initial := by
        constructor
        calc
          base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) =
              lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) :=
            hBaseUAt (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
          _ = 0 := hInitial
      obstacle := by
        constructor
        filter_upwards [hObstacle] with y hy
        have hp : base.maps.P base.objects.w y = maps.P lim.u y := by
          calc
            _ = maps.P base.objects.w y :=
              congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P base.objects.w y) hBaseMaps
            _ = maps.P lim.u y := congrArg (fun w : d.X => maps.P w y) hBaseW
        rw [hp]
        exact hy
      reaction_bounds := by
        constructor
        exact hBounds
      equation := hEquation
      contact := by
        constructor
        filter_upwards [hContact] with y hy
        have hp : base.maps.P base.objects.w y = maps.P lim.u y := by
          calc
            _ = maps.P base.objects.w y :=
              congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P base.objects.w y) hBaseMaps
            _ = maps.P lim.u y := congrArg (fun w : d.X => maps.P w y) hBaseW
        rw [hp]
        exact hy
    }

private theorem cDataRegSol_selected_c11_output {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (hLimPath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, lim.U t = ULimit t.val)
    (source : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC7SourceData d maps lim)
    (hC11 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit) :
    C14RegSolProviderC11Output d maps lim := by
  rcases hC11 with
    ⟨hMono, hWeakU, hWeakDu, hWeakXi, hWeakMu, hContinuous, hZero,
      hRepLimit, hWeakPath, hDerivative, hObstacle, hBounds, hEquation⟩
  refine ⟨hMono, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDerivative, ?_, hObstacle, hBounds,
    hEquation⟩
  · intro L
    simpa only [lim.selected_u] using hWeakU L
  · intro L
    simpa only [lim.selected_du] using hWeakDu L
  · intro L
    have hxiEq (k : ℕ) : lim.xiSeq k = lim.xiSource (lim.subseq k) := by
      apply Lp.ext
      exact lim.selected_xi k
    simpa only [hxiEq] using hWeakXi L
  · intro g
    simpa only [lim.selected_mu] using
      hWeakMu (g : PParabolic.Space n × ℝ → ℝ) (Lp.memLp g)
  · intro t ht L
    let t' : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T := ⟨t, ht.1, ht.2⟩
    have hSeq (k : ℕ) :
        L (lim.USeq k t') = L (lim.USource (lim.subseq k) t) := by
      have h := lim.selected_path k t'
      simpa only [t'] using congrArg L h
    have hTarget : L (lim.U t') = L (ULimit t) := by
      have h := hLimPath t'
      simpa only [t'] using congrArg L h
    have hWeakSeq := (hWeakPath t ht.1 ht.2 L).congr'
      (Filter.Eventually.of_forall fun k => (hSeq k).symm)
    simpa only [hTarget.symm] using hWeakSeq
  · intro k
    have hInside : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T :=
      self_mem_ae_restrict measurableSet_Ioo
    have hSourcePath := (source.source_c7 (lim.subseq k)).2.2.1
    filter_upwards [hInside, hSourcePath] with t ht hPath
    change ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (lim.uSeq k) :
      Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) t =
        (if ht : t ∈ Set.Ioo 0 d.T then
          lim.USeq k (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)
    simp only [dif_pos ht]
    calc
      _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d (lim.uSource (lim.subseq k)) t := by
        exact congrArg (fun z : d.X => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d z t)
            (lim.selected_u k)
      _ = lim.USource (lim.subseq k) t := hPath.symm
      _ = lim.USeq k (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) := by
        simpa using (lim.selected_path k (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩)).symm
  · have hInside : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T :=
      self_mem_ae_restrict measurableSet_Ioo
    filter_upwards [hInside, hRepLimit] with t ht hPath
    change ((PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d lim.u :
      Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) t =
        (if ht : t ∈ Set.Ioo 0 d.T then
          lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) else 0)
    simp only [dif_pos ht]
    calc
      _ = ULimit t := hPath.symm
      _ = lim.U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩) := by
        simpa using (hLimPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht⟩)).symm
  · have hInitial : lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0 := by
      calc
        lim.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) =
            ULimit (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos).val := hLimPath _
        _ = ULimit 0 := by simp
        _ = 0 := hZero
    exact hInitial

/-- Apply the regularized-solution and variational-inequality hypotheses to the same selected source objects and
return one canonical carrier with all conclusions indexed by that base. -/
private def cDataRegSolApplyC14 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC12 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim selected.source.epsilon h₁ g)
    (hStep1Provider : selectedStepProvider d maps lim selected.source.epsilon g)
    (hC14Provider : selectedC14Provider d maps lim selected.source.epsilon g) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14StageResult d maps selected := by
  have hP := sections.value_sections.holds
  have hG := sections.gradient_sections.holds
  have source := selected.source
  have hC11 := selected.c11_body
  let base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d := selected.base
  have hBaseLimits : base.c11Limits = lim := selected.base_c11Limits
  have hBaseObjects0 := base.objects_are_c11_limits
  have hBaseObjects : base.objects =
      ({ w := lim.u, derivative := lim.du, U := lim.U } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) := by
    have hRecord :
        (⟨base.c11Limits.u, base.c11Limits.du,
          base.c11Limits.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) =
        (⟨lim.u, lim.du, lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
      congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
        (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) hBaseLimits
    exact hBaseObjects0.trans hRecord
  have hBaseUAt (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      base.objects.U t = lim.U t := by
    rw [hBaseObjects]
  have hBasePath (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      base.objects.U t = ULimit t.val := selected.base_path t
  have hLimPath : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, lim.U t = ULimit t.val := by
    intro t
    exact (hBaseUAt t).symm.trans (hBasePath t)
  have hC11Output :=
    cDataRegSol_selected_c11_output d maps lim ULimit hLimPath source hC11
  have hC12Output :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c12_selected_input d maps lim ULimit selected.source.epsilon h₁ g hC11 hC12
  have hStep1Output :=
    hStep1Provider hP hG selected.source.epsilon_pos selected.source.epsilon_tendsto_zero
      selected.source.source_flux selected.source.source_c7 selected.source.source_reaction
      lim.selected_u lim.selected_du lim.selected_mu lim.selected_path
      lim.selected_xi hC11Output hC12Output
  have hC14Output :=
    hC14Provider hP hG selected.source.epsilon_pos selected.source.epsilon_tendsto_zero
      selected.source.source_flux selected.source.source_c7 selected.source.source_reaction
      lim.selected_u lim.selected_du lim.selected_mu lim.selected_path
      lim.selected_xi hC11Output hC12Output hStep1Output
  rcases hC14Output with ⟨hInitial, hObstacle, hBounds, hEquation, hContact⟩
  have hBaseMaps : base.maps = maps := selected.base_maps
  have hBaseW : base.objects.w = lim.u := by
    have h := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w) hBaseObjects
    simpa using h
  have hBaseDu : base.objects.derivative = lim.du := by
    have h := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.derivative) hBaseObjects
    simpa using h
  have hBasePAt (w : d.X) : base.maps.P w = maps.P w := by
    exact congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P w) hBaseMaps
  have hBaseGAt (w : d.X) : base.maps.G w = maps.G w := by
    exact congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G w) hBaseMaps
  have hBaseGsol : base.maps.G base.objects.w = maps.G lim.u := by
    calc
      _ = maps.G base.objects.w :=
        congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G base.objects.w) hBaseMaps
      _ = maps.G lim.u := congrArg (fun w : d.X => maps.G w) hBaseW
  have hEquationTransport :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
        base.objects.derivative lim.mu :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolTransportEquation d maps base lim hBaseDu hBasePAt hBaseGAt
      hBaseGsol hEquation
  have c14 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolMakeC14 d maps lim base hBaseLimits hBaseUAt hBaseMaps
    hBaseW hInitial hObstacle hBounds hEquationTransport hContact
  rcases hC11 with
    ⟨_, _, _, _, _, hContinuous, hZero, hRepLimit, _, hDerivative, _, _, _⟩
  have hC14Input : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input d maps lim := by
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input
    refine ⟨⟨ULimit, hContinuous, hZero, hRepLimit, hDerivative⟩,
      ?_, ?_, ?_, ?_⟩
    · exact hObstacle
    · exact hBounds
    · exact hEquation
    · exact hContact
  exact ⟨c14, hC14Input⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolApplyC15 {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit)
    (c14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 d selected.base)
    (hC14Input : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15Input d maps lim)
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC15Provider : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.selectedC15Provider d maps lim selected.source.epsilon g) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC15 d selected.base c14 := by
  have hP := sections.value_sections.holds
  have hG := sections.gradient_sections.holds
  let base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d := selected.base
  have hBaseLimits : base.c11Limits = lim := selected.base_c11Limits
  have hBaseObjects0 := base.objects_are_c11_limits
  have hBaseObjects : base.objects =
      ({ w := lim.u, derivative := lim.du, U := lim.U } : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) := by
    have hRecord :
        (⟨base.c11Limits.u, base.c11Limits.du,
          base.c11Limits.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) =
        (⟨lim.u, lim.du, lim.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d) :=
      congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d =>
        (⟨l.u, l.du, l.U⟩ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d)) hBaseLimits
    exact hBaseObjects0.trans hRecord
  have hBaseW : base.objects.w = lim.u := by
    have h := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.w) hBaseObjects
    simpa using h
  have hBaseDu : base.objects.derivative = lim.du := by
    have h := congrArg (fun o : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolObjects d => o.derivative) hBaseObjects
    simpa using h
  have hBaseMaps : base.maps = maps := selected.base_maps
  have hBasePAt (w : d.X) : base.maps.P w = maps.P w := by
    exact congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P w) hBaseMaps
  have hBaseGAt (w : d.X) : base.maps.G w = maps.G w := by
    exact congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G w) hBaseMaps
  have hBaseGsol : base.maps.G base.objects.w = maps.G lim.u := by
    calc
      _ = maps.G base.objects.w :=
        congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G base.objects.w) hBaseMaps
      _ = maps.G lim.u := congrArg (fun w : d.X => maps.G w) hBaseW
  have hC15Output := hC15Provider hP hG hC14Input
  rcases hC15Output with ⟨hVariational, hC15Equation, hC15Bounds, hC15Contact⟩
  have hC14Reaction : c14.reaction = lim.mu := by
    calc
      c14.reaction = base.c11Limits.mu := c14.reaction_is_selected_c11_limit
      _ = lim.mu := congrArg (fun l : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d => l.mu) hBaseLimits
  have hC15EquationTransport :
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolEquation d base.maps.P base.maps.G base.objects.w
        base.objects.derivative c14.reaction := by
    rw [hC14Reaction]
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolTransportEquation d maps base lim hBaseDu hBasePAt hBaseGAt
      hBaseGsol hC15Equation
  refine {
    variational := ?_
    residual_equation := hC15EquationTransport
    reaction_bounds := ?_
    contact := ?_
  }
  · constructor
    intro v hv
    have hFeasible : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ maps.P v y := by
      filter_upwards [hv] with y hy
      have hEval : base.maps.P v y = maps.P v y :=
        congrArg (fun z : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => z y) (hBasePAt v)
      rw [← hEval]
      exact hy
    have hSource := hVariational v hFeasible
    have hSourceResidual : 0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G lim.u lim.du v := by
      unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual
      linarith
    have hResidualEq :
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d base.maps.P base.maps.G base.objects.w
            base.objects.derivative v =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G lim.u lim.du v := by
      have hPmap : base.maps.P = maps.P := congrArg
        (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P) hBaseMaps
      have hGmap : base.maps.G = maps.G := congrArg
        (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.G) hBaseMaps
      calc
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d base.maps.P base.maps.G base.objects.w
            base.objects.derivative v =
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P base.maps.G base.objects.w
            base.objects.derivative v := congrArg
              (fun P : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d =>
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d P base.maps.G base.objects.w
                  base.objects.derivative v) hPmap
        _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G base.objects.w
            base.objects.derivative v := congrArg
              (fun G : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d =>
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P G base.objects.w
                  base.objects.derivative v) hGmap
        _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G lim.u
            base.objects.derivative v := congrArg
              (fun w : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXType d =>
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G w
                  base.objects.derivative v) hBaseW
        _ = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G lim.u lim.du v := congrArg
              (fun du : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolXStarType d =>
                PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d maps.P maps.G lim.u du v) hBaseDu
    rw [hResidualEq]
    exact hSourceResidual
  · constructor
    filter_upwards [hC15Bounds] with y hy
    have hReaction : c14.reaction y = lim.mu y :=
      congrArg (fun r : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => r y) hC14Reaction
    rw [hReaction]
    exact hy
  · constructor
    filter_upwards [hC15Contact] with y hy
    have hReaction : c14.reaction y = lim.mu y :=
      congrArg (fun r : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) => r y) hC14Reaction
    have hp : base.maps.P base.objects.w y = maps.P lim.u y := by
      calc
        _ = maps.P base.objects.w y :=
          congrArg (fun m : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d => m.P base.objects.w y) hBaseMaps
        _ = maps.P lim.u y := congrArg (fun w : d.X => maps.P w y) hBaseW
    have hGap : base.maps.P base.objects.w y - d.psiExtension y =
        maps.P lim.u y - d.psiExtension y :=
      congrArg (fun z : ℝ => z - d.psiExtension y) hp
    have hReactionTerm :
        c14.reaction y * (base.maps.P base.objects.w y - d.psiExtension y) =
          lim.mu y * (base.maps.P base.objects.w y - d.psiExtension y) :=
      congrArg (fun z : ℝ => z * (base.maps.P base.objects.w y - d.psiExtension y))
        hReaction
    have hGapTerm :
        lim.mu y * (base.maps.P base.objects.w y - d.psiExtension y) =
          lim.mu y * (maps.P lim.u y - d.psiExtension y) :=
      congrArg (fun z : ℝ => lim.mu y * z) hGap
    calc
      c14.reaction y * (base.maps.P base.objects.w y - d.psiExtension y) =
          lim.mu y * (base.maps.P base.objects.w y - d.psiExtension y) := hReactionTerm
      _ = lim.mu y * (maps.P lim.u y - d.psiExtension y) := hGapTerm
      _ = 0 := hy

private noncomputable def cData_regularized_solution_from_selected
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (selected : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolSelectedLimits d maps sections lim ULimit)
    (base : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolBase d) (hBaseSelected : base = selected.base)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC12 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim selected.source.epsilon h₁ g)
    (hStep1Provider : selectedStepProvider d maps lim selected.source.epsilon g)
    (hC14Provider : selectedC14Provider d maps lim selected.source.epsilon g)
    (hC15Provider : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.selectedC15Provider d maps lim (selected.source.epsilon) g)
    (hUnique : C14RegSolUniqueProvider) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol d := by
  cases hBaseSelected
  have hP := sections.value_sections.holds
  have hG := sections.gradient_sections.holds
  let c14Stage := cDataRegSolApplyC14 d maps sections lim ULimit selected h₁ g hC12
    hStep1Provider hC14Provider
  let c14 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC14 d selected.base := c14Stage.c14
  have c15 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRegSolApplyC15 d maps sections lim ULimit selected c14
    c14Stage.c15_input g hC15Provider
  have hUniqueBridge : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolUniqueBridge d maps sections := by
    intro u du mu U hC14
    exact hUnique d maps.P maps.G hP hG u du mu U hC14
  exact {
    maps := maps
    sections := sections
    lim := lim
    ULimit := ULimit
    selected := selected
    base := selected.base
    base_is_selected := rfl
    c14 := c14
    c15 := c15
    unique := hUniqueBridge
  }

end Wiener.Resolutivity.Obstacle
end



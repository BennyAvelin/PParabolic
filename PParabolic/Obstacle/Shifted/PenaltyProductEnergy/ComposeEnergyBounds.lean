/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.DiagonalEnergy
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Joint
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.JointProductBound
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXAddCommMonoid {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    AddCommMonoid d.X := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXAdd d).toAddCommMonoid

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXAdd d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXSpace d)

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance ℝ
    (inferInstance : NormedField ℝ) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5MainXStarSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s5Finite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d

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

private abbrev c12CanonicalAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (k : ℕ) : Prop :=
∃ v : d.X, ∃ V : ℝ → d.H,
  ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
  (∀ t, 0 ≤ t → t ≤ d.T →
    ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    P v y = max (d.psiExtension y - P (u k) y - epsilon k) 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    P v y > 0 →
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    G v y =
      if P v y > 0 then
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (u k) y
      else 0) ∧
  (∀ t, 0 ≤ t → t ≤ d.T →
    (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          if P v y > 0 then
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (u k) y)
          else 0 ∂volume =
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)

private abbrev c12CanonicalC9 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (du : ℕ → d.XStar)
    (U : ℕ → ℝ → d.H) : Prop :=
  ∀ k, cDataC12Step2C7At d P G epsilon u du U k → c12CanonicalAt d P G epsilon u k

private abbrev c12RestrictedAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (k : ℕ) : Prop :=
∃ v : d.X, ∃ V : ℝ → d.H,
      ContinuousOn V (Set.Icc 0 d.T) ∧
      V 0 = 0 ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
      (∀ᵐ y ∂volume.restrict d.Q,
        P v y = max (d.psiExtension y - P (u k) y - epsilon k) 0) ∧
      (∀ t, 0 ≤ t → t ≤ d.T →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              if P v y > 0 then
                inner ℝ
                  (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                    PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (u k) y)
              else 0 ∂volume =
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
              max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
              max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)

private theorem c12_project_c9 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (k : ℕ)
    (ha : c12CanonicalAt d P G epsilon u k) : c12RestrictedAt d P G epsilon u k := by
  obtain ⟨v,V,hc,hz,ht,_hcut,hval,_hsat,_hgrad,henergy⟩ := ha
  exact ⟨v,V,hc,hz,ht,hval,henergy⟩

private abbrev c12BetaOutput {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (k : ℕ) : Prop :=
  (∀ᵐ y ∂volume.restrict d.Q, P (u k) y ≥ d.psiExtension y - epsilon k) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (u k) y - d.psiExtension y)) ∧
    -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (u k) y - d.psiExtension y)) ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
    -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
      -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (u k) y - d.psiExtension y)) * (P (u k) y - d.psiExtension y) ∧
    -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (u k) y - d.psiExtension y)) * (P (u k) y - d.psiExtension y) ≤ 0)

private theorem c12_run_joint {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (hG : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (k : ℕ) (he : 0 < epsilon k)
    (ha : c12CanonicalAt d P G epsilon u k) : c12BetaOutput d P epsilon u k := by
  have hh : c12RestrictedAt d P G epsilon u k := c12_project_c9 d P G epsilon u k ha
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_capped_penalty_step2_joint d (epsilon k) he P hP G hG (u k) hh

private abbrev c12C9OutputAt {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X)
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (k : ℕ) : Prop :=
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y-epsilon k ≤ P (u k) y) ∧
  (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
    0 ≤ rho k y ∧ rho k y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
    -epsilon k * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
      rho k y * (P (u k) y-d.psiExtension y) ∧
    rho k y * (P (u k) y-d.psiExtension y) ≤ 0)

private theorem c12_transport_ae {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (hm : ν = μ) (f ψ h r β : α → ℝ) (e : ℝ)
    (hr : r =ᵐ[μ] β)
    (hh : (∀ᵐ y ∂ν, ψ y-e ≤ f y) ∧
      (∀ᵐ y ∂ν, 0 ≤ β y ∧ β y ≤ h y ∧
        -e*h y ≤ β y*(f y-ψ y) ∧ β y*(f y-ψ y) ≤ 0)) :
    (∀ᵐ y ∂μ, ψ y-e ≤ f y) ∧
      (∀ᵐ y ∂μ, 0 ≤ r y ∧ r y ≤ h y ∧
        -e*h y ≤ r y*(f y-ψ y) ∧ r y*(f y-ψ y) ≤ 0) := by
  rcases hh with ⟨h1,h2⟩
  rw [hm] at h1 h2
  refine ⟨h1, ?_⟩
  filter_upwards [h2, hr] with y hy hρ
  rw [hρ]
  exact hy

private theorem c12_transport_joint {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X)
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (k : ℕ)
    (hr : (rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)))
    (hh : c12BetaOutput d P epsilon u k) : c12C9OutputAt d P epsilon u rho k := by
  have hm : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  exact c12_transport_ae (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (volume.restrict d.Q) hm
    (P (u k)) d.psiExtension (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) (rho k)
    (fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
      (P (u k) y-d.psiExtension y))) (epsilon k) hr hh

private theorem c12Canonical_to_c9 {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (hG : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h9 : c12CanonicalC9 d P G epsilon u du U) :
    cDataC12Step2C9 d P G epsilon u du U rho := by
  intro k he hr h7
  have ha : c12CanonicalAt d P G epsilon u k := h9 k h7
  have hb : c12BetaOutput d P epsilon u k := c12_run_joint d P G hP hG epsilon u k he ha
  exact c12_transport_joint d P epsilon u rho k hr hb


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


private abbrev c12ParentResult {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u₀ : d.X) : Prop :=
    (∃ h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => rho k y * (P (u k) y-d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧
        Tendsto (fun k => epsilon k * ‖h₁‖) atTop (𝓝 0) ∧
        Tendsto (fun k => ‖g k‖) atTop (𝓝 0)) ∧
    Filter.limsup (fun k => ∫ y, inner ℝ (xi k y)
      (G (u k) y-G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0

private abbrev c12JointRaw {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X) (μ : Measure (PParabolic.Space n × ℝ)) : Prop :=
    ∃ h₁ : Lp ℝ 1 μ,
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 μ,
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] fun y =>
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k) (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (u k) y-d.psiExtension y)) * (P (u k) y-d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧ Tendsto (fun k => ‖g k‖) atTop (𝓝 0)

private theorem c12JointRaw_product {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (u : ℕ → d.X)
    (hh : c12JointRaw d P epsilon u (volume.restrict d.Q)) :
    c12JointRaw d P epsilon u (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hm : volume.restrict d.Q = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure] using PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d
  exact hm ▸ hh

private theorem c12_transfer_product {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g r b f : α → ℝ) (hg : g =ᵐ[μ] fun y => b y * f y)
    (hr : r =ᵐ[μ] b) : g =ᵐ[μ] fun y => r y * f y := by
  filter_upwards [hg, hr] with y hgy hry
  exact hgy.trans (congrArg (fun z : ℝ => z * f y) hry.symm)

private theorem c12JointRaw_parent {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (hzero : Tendsto epsilon atTop (𝓝 0)) (u : ℕ → d.X)
    (rho : ℕ → Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hr : ∀ k, (rho k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y-d.psiExtension y)))
    (raw : c12JointRaw d P epsilon u (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    ∃ h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => rho k y * (P (u k) y-d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧
        Tendsto (fun k => epsilon k * ‖h₁‖) atTop (𝓝 0) ∧
        Tendsto (fun k => ‖g k‖) atTop (𝓝 0) := by
  obtain ⟨h,hh,g,hg,hn,hlim⟩ := raw
  have hident : ∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => rho k y * (P (u k) y-d.psiExtension y) := by
    intro k
    exact c12_transfer_product (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) (g k) (rho k)
      (fun y => -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y (P (u k) y-d.psiExtension y)))
      (fun y => P (u k) y-d.psiExtension y) (hg k) (hr k)
  have hz : Tendsto (fun k => epsilon k * ‖h‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hzero.mul_const ‖h‖
  exact ⟨h,hh,g,hident,hn,hz,hlim⟩

private theorem c12Joint_estimate {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (hG : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G v (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (he : ∀ k, 0 < epsilon k) (hz : Tendsto epsilon atTop (𝓝 0))
    (u : ℕ → d.X) (du : ℕ → d.XStar) (U : ℕ → ℝ → d.H)
    (h7 : cDataC12Step2C7 d P G epsilon u du U)
    (h9 : c12CanonicalC9 d P G epsilon u du U) :
    c12JointRaw d P epsilon u (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have ht := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step1_product_bound_joint d P hP G hG epsilon he hz u du U
  change cDataC12Step2C7 d P G epsilon u du U → c12CanonicalC9 d P G epsilon u du U →
    c12JointRaw d P epsilon u (volume.restrict d.Q) at ht
  exact c12JointRaw_product d P epsilon u (ht h7 h9)

private theorem c12_parent_compose
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, P v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (v.val t) x)
    (hG : ∀ v : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, G v (x,t) =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (hzero : Tendsto epsilon atTop (𝓝 0))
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
    (h7 : cDataC12Step2C7 d P G epsilon u du U)
    (h9base : c12CanonicalC9 d P G epsilon u du U)
    (h11 : cDataC12Step2C11 d P G u du U xi rho u₀ du₀ U₀ xi₀ rho₀) :
    c12ParentResult d P G epsilon u xi rho u₀ := by
  have h9 : cDataC12Step2C9 d P G epsilon u du U rho :=
    c12Canonical_to_c9 d P G hP hG epsilon u du U rho h9base
  have ht := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_diagonal_energy n p d P G hP hG epsilon
    hepsilon hzero u du U xi rho u₀ du₀ U₀ xi₀ rho₀ hXi hRho
  change cDataC12Step2C7 d P G epsilon u du U →
    cDataC12Step2C9 d P G epsilon u du U rho →
    cDataC12Step2C11 d P G u du U xi rho u₀ du₀ U₀ xi₀ rho₀ →
    cDataC12Step2Result d P G epsilon u du U xi rho u₀ du₀ U₀ at ht
  have hs : cDataC12Step2Result d P G epsilon u du U xi rho u₀ du₀ U₀ := ht h7 h9 h11
  have hp : c12JointRaw d P epsilon u (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    c12Joint_estimate d P G hP hG epsilon hepsilon hzero u du U h7 h9base
  exact ⟨c12JointRaw_parent d P epsilon hzero u rho hRho hp, hs.2.2.2.2.2.2.2.2⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_penalty_product_energy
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
    (hC9Step1 : ∀ k,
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
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) → (
∃ v : d.X, ∃ V : ℝ → d.H,
  ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
    V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
  (∀ t, 0 ≤ t → t ≤ d.T →
    ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    P v y = max (d.psiExtension y - P (u k) y - epsilon k) 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    P v y > 0 →
      -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
        (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
        (P (u k) y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
  (∀ᵐ y ∂volume.restrict d.Q,
    G v y =
      if P v y > 0 then
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (u k) y
      else 0) ∧
  (∀ t, 0 ≤ t → t ≤ d.T →
    (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          if P v y > 0 then
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (u k) y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (u k) y)
          else 0 ∂volume =
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)))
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
    (∃ h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      ∃ g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
        (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
          fun y => rho k y * (P (u k) y-d.psiExtension y)) ∧
        (∀ k, ‖g k‖ ≤ epsilon k * ‖h₁‖) ∧
        Tendsto (fun k => epsilon k * ‖h₁‖) atTop (𝓝 0) ∧
        Tendsto (fun k => ‖g k‖) atTop (𝓝 0)) ∧
    Filter.limsup (fun k => ∫ y, inner ℝ (xi k y)
      (G (u k) y-G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0 := by
  change Wiener.Resolutivity.Obstacle.c12ParentResult d P G epsilon u xi rho u₀
  have h7 : Wiener.Resolutivity.Obstacle.cDataC12Step2C7 d P G epsilon u du U := hC7
  have h9base : Wiener.Resolutivity.Obstacle.c12CanonicalC9 d P G epsilon u du U := hC9Step1
  have h11 : Wiener.Resolutivity.Obstacle.cDataC12Step2C11 d P G u du U xi rho u₀ du₀ U₀ xi₀ rho₀ := hC11
  exact Wiener.Resolutivity.Obstacle.c12_parent_compose d P G _hPsource _hGsource epsilon hepsilon _hepsilon_zero
    u du U xi rho u₀ du₀ U₀ xi₀ rho₀ hXi hRho h7 h9base h11

end Wiener.Resolutivity.Obstacle

end

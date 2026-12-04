/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.StepOneGrouped
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9StepOneJointXStarNormedAddCommGroup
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9StepOneJointXStarNormedSpace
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9StepOneJointXStarModule
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ
    (Lp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9StepOneJointXStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9StepOneJointXStarNormedSpace d)

/-- The barrier construction stated with the joint value and gradient maps. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C9_step1_joint
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (epsilon : ℕ → ℝ) (hepsilon : ∀ k, 0 < epsilon k)
    (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (Uk : ℕ → ℝ → d.H) :
    let C11C7At : ℕ → Prop := fun k =>
(ContinuousOn (Uk k) (Set.Icc 0 d.T) ∧ Uk k 0 = 0 ∧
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
          ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d));
    ∀ k, C11C7At k →
(∃ v : d.X, ∃ V : ℝ → d.H,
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
              (P (uk k) y - d.psiExtension y) =
                max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
        (∀ᵐ y ∂volume.restrict d.Q,
          G v y =
            if P v y > 0 then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y
            else 0) ∧
        (∀ t, 0 ≤ t → t ≤ d.T →
          (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
              ∫ y in (d.D ×ˢ Set.Ioo 0 t),
                if P v y > 0 then
                  inner ℝ
                    (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                      PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y))
                    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - G (uk k) y)
                else 0 ∂volume =
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
                max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
            ∫ y in (d.D ×ˢ Set.Ioo 0 t),
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
                max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)) := by
  intro C11C7At k hC7
  have hUcont : ContinuousOn (Uk k) (Set.Icc 0 d.T) := hC7.1
  have hU0 : Uk k 0 = 0 := hC7.2.1
  have hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Uk k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t := hC7.2.2.1
  have hDeriv := hC7.2.2.2.1
  have hEquation := hC7.2.2.2.2
  have hInclusion :=
    (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_spec p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T).2.1 (uk k)
  have hIntegral (w : d.V) (φ : ℝ → ℝ) :
      (∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((uk k).val t))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
        ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
    apply integral_congr_ae
    filter_upwards [hInclusion] with t ht
    exact congrArg (fun a => inner ℝ a
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t) ht
  have hWeak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d (uk k) (duk k) := by
    intro w φ hφ hcompact hsupport
    calc
      (∫ t, duk k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
          -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
            ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hDeriv w φ hφ hcompact hsupport
      _ = -(∫ t, inner ℝ
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ((uk k).val t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
            ∂PParabolic.FunctionSpaces.timeMeasure d.T) := congrArg Neg.neg (hIntegral w φ)
  have hSource :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_step_one_source_energy_grouped
      d P hP G hG (uk k) (duk k) (Uk k) (epsilon k) (hepsilon k)
      hUcont hU0 hUae hWeak hEquation
  rcases hSource with
    ⟨uψ, Hψ, gψ, Gψ, v, _hSourceData, V, hPathTestData, hEnergy⟩
  rcases hPathTestData with
    ⟨⟨hVcont, hV0, hVtime⟩, hTest, hValue, hSaturation, hGradient⟩
  exact ⟨v, V, hVcont, hV0, hVtime, hTest, hValue, hSaturation,
    hGradient, hEnergy⟩
end Wiener.Resolutivity.Obstacle
end

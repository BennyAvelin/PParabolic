/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
public import PParabolic.Existence.Rothe.Legacy.SmoothObstacleAdmissibility
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Construction
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ComposeAllTimes
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.TupleExtend
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9StepGroupedModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
/-- The barrier construction with one fixed source obstacle and level test. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_step_one_source_energy_grouped {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H) (epsilon : ℝ) (he : 0 < epsilon)
    (hU : ContinuousOn U (Icc 0 d.T)) (hU0 : U 0 = 0)
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hUweak : PParabolic.Existence.Internal.Resolutivity.Obstacle.c3EvolutionDerivativeIdentity d u du)
    (hC7 : ∀ w : d.X,
      (∫ s, du s (w.val s) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y)) (J w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y) * P w y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∃ (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (Gψ : d.XStar) (v : d.X),
((PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
         v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
           (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he.le⟩ (-(uψ-u).val t)) ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
         (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0) ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
         (v.val t).val.fst.val.snd x = if epsilon < ((uψ-u).val t).val.snd x then
           ((uψ-u).val t).val.fst.val.snd x else 0)) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0)) ∧ ∃ V : ℝ → d.H,
      ((ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t)) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
        ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, J v y =
        if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0)) ∧
      (∀ t, 0 ≤ t → t ≤ d.T →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
          (∫ y in d.D ×ˢ Ioo 0 t, if P v y > 0 then
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y) else 0) =
          (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ∧
        (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ≤ 0) := by
  let R := fun (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (v : d.X) => ((PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
         v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
           (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he.le⟩ (-(uψ-u).val t)) ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
         (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0) ∧
       (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
         (v.val t).val.fst.val.snd x = if epsilon < ((uψ-u).val t).val.snd x then
           ((uψ-u).val t).val.fst.val.snd x else 0)) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0))
  let S := fun (_uψ : d.X) (_Hψ : ℝ → d.H) (_gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (_Gψ : d.XStar) (v : d.X) (V : ℝ → d.H) => (ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t)) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
        ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, J v y =
        if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0)
  let T := fun (_uψ : d.X) (_Hψ : ℝ → d.H) (_gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (_Gψ : d.XStar) (v : d.X) (V : ℝ → d.H) => (∀ t, 0 ≤ t → t ≤ d.T →
        (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
          (∫ y in d.D ×ˢ Ioo 0 t, if P v y > 0 then
            inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (J u y))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y) else 0) =
          (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ∧
        (∫ y in d.D ×ˢ Ioo 0 t, (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
          max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y) ≤ 0)
  change ∃ uψ Hψ gψ Gψ v, R uψ Hψ gψ Gψ v ∧
    ∃ V, S uψ Hψ gψ Gψ v V ∧ T uψ Hψ gψ Gψ v V
  apply PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_extend_tuple R S T
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_construction d P hP J hJ u U epsilon he hU hU0 hUae
  · intro uψ Hψ gψ Gψ v V hr hs
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_energy_for_fixed_source_test d P hP J hJ uψ u v Gψ du Hψ U V gψ epsilon he
      hr.1.1 hU hUae hUweak hC7 hs.1.1 hs.1.2.1 hs.1.2.2
      hr.1.2.2.1 hr.1.2.1 hs.2.2.1 hs.2.2.2.2 hs.2.1
end Wiener.Resolutivity.Obstacle
end

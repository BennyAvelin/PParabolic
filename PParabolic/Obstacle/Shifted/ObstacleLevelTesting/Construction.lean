/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.FixedTest
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.TestBundle
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ConstructionModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem augmentTuple {A B C D E : Type*} (R S : A → B → C → D → E → Prop)
    (hR : ∃ a b c d e, R a b c d e)
    (hS : ∀ a b c d e, R a b c d e → S a b c d e) :
    ∃ a b c d e, R a b c d e ∧ S a b c d e := by
  obtain ⟨a,b,c,d,e,ha⟩ := hR
  exact ⟨a,b,c,d,e,ha,hS a b c d e ha⟩
/-- Construct one source test with its time trace and fixed value and gradient formulas. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_construction {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (J : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hJ : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      J u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (u : d.X) (U : ℝ → d.H) (epsilon : ℝ) (he : 0 < epsilon)
    (hU : ContinuousOn U (Icc 0 d.T)) (hU0 : U 0 = 0)
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t) :
    ∃ (uψ : d.X) (Hψ : ℝ → d.H)
      (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (v : d.X),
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
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0)) ∧ (∃ V : ℝ → d.H,
      (ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t)) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
        ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, J v y =
        if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0)) := by
  apply Wiener.Resolutivity.Obstacle.augmentTuple
    (fun (uψ : d.X) (Hψ : ℝ → d.H) (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (Gψ : d.XStar) (v : d.X) =>
(PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ ∧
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
    (fun (_uψ : d.X) (_Hψ : ℝ → d.H) (_gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (_Gψ : d.XStar) (v : d.X) =>
∃ V : ℝ → d.H,
      (ContinuousOn V (Icc 0 d.T) ∧ V 0 = 0 ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t)) ∧
      (∀ t, 0 ≤ t → t ≤ d.T → ∃ w : d.X,
        ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T, w.val s = if s ∈ Ioo 0 t then v.val s else 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, J v y =
        if 0 < P v y then PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y - J u y else 0))
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_fixed_test_source_values d P hP u epsilon he
  · intro uψ Hψ gψ Gψ v h
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_test_bundle d P hP J hJ uψ u v Hψ U gψ Gψ epsilon he
      h.1.1 hU hU0 hUae h.1.2.2.1 h.1.2.2.2
end Wiener.Resolutivity.Obstacle
end

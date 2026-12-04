/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.ActualFull
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.SourceSaturation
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
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9FixedTestModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)
private theorem augmentTuple {A B C D E : Type*}
    (R S : A → B → C → D → E → Prop)
    (hR : ∃ a b c d e, R a b c d e)
    (hS : ∀ a b c d e, R a b c d e → S a b c d e) :
    ∃ a b c d e, R a b c d e ∧ S a b c d e := by
  obtain ⟨a,b,c,d,e,ha⟩ := hR
  exact ⟨a,b,c,d,e,ha,hS a b c d e ha⟩

/-- One source obstacle and test provide the level formulas and saturation together. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_fixed_test_source_values {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ (u : d.X), ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (u : d.X) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ (uψ : d.X) (Hψ : ℝ → d.H)
      (gψ : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (Gψ : d.XStar) (v : d.X),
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
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) := by
  apply Wiener.Resolutivity.Obstacle.augmentTuple
    (fun a b c e (v : d.X) =>
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d a b c e ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
         v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
           (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he.le⟩ (-(a-u).val t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
         (v.val t).val.fst.val.fst x = max (((a-u).val t).val.snd x - epsilon) 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
         (v.val t).val.fst.val.snd x = if epsilon < ((a-u).val t).val.snd x then
           ((a-u).val t).val.fst.val.snd x else 0))
    (fun _a _b _c _e (v : d.X) =>
      (∀ᵐ y ∂volume.restrict d.Q, P v y = max (d.psiExtension y - P u y - epsilon) 0) ∧
      (∀ᵐ y ∂volume.restrict d.Q, 0 < P v y →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0))
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_level_test_exists d u epsilon he.le
  · intro a b c e v h
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_value_saturation d P hP a u v b c e epsilon he h.1 h.2.2.1
end Wiener.Resolutivity.Obstacle
end

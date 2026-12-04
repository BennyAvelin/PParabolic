/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Obstacle
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LevelTest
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

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9ActualTestNormed {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.X := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d

private theorem pairWitness {A B C D E : Type*}
    (P : A → B → C → D → Prop) (Q : A → E → Prop)
    (hP : ∃ a b c d, P a b c d) (hQ : ∀ a, ∃ e, Q a e) :
    ∃ a b c d e, P a b c d ∧ Q a e := by
  obtain ⟨a, b, c, d, hp⟩ := hP
  obtain ⟨e, hq⟩ := hQ a
  exact ⟨a, b, c, d, e, hp, hq⟩

private theorem extendWitness {A : Type*} (P Q R : A → Prop)
    (h : ∃ a, P a) (hQ : ∀ a, P a → Q a) (hR : ∀ a, P a → R a) :
    ∃ a, P a ∧ Q a ∧ R a := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha, hQ a ha, hR a ha⟩

/-- The source obstacle and the positive-level difference test share the same graph data. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_level_test_exists {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (epsilon : ℝ) (he : 0 ≤ epsilon) :
    ∃ (uψ : d.X) (Hψ : ℝ → d.H)
      (gψ : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)))
      (Gψ : d.XStar) (v : d.X),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d uψ Hψ gψ Gψ ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-(uψ-u).val t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v.val t).val.fst.val.fst x = max (((uψ-u).val t).val.snd x - epsilon) 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v.val t).val.fst.val.snd x = if epsilon < ((uψ-u).val t).val.snd x then
          ((uψ-u).val t).val.fst.val.snd x else 0) := by
  apply Wiener.Resolutivity.Obstacle.pairWitness
    (fun a b c e => PParabolic.Existence.Internal.Resolutivity.Obstacle.c3ObstacleAdmissibilityStepOneData d a b c e)
    (fun a (v : d.X) =>
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-(a-u).val t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v.val t).val.fst.val.fst x = max (((a-u).val t).val.snd x - epsilon) 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v.val t).val.fst.val.snd x = if epsilon < ((a-u).val t).val.snd x then
          ((a-u).val t).val.fst.val.snd x else 0))
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_obstacle_exists d
  · intro a
    apply Wiener.Resolutivity.Obstacle.extendWitness
      (fun v : d.X => ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        v.val t = PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart d.dimension_pos p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) ⟨epsilon, he⟩ (-(a-u).val t))
      (fun v : d.X => ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v.val t).val.fst.val.fst x = max (((a-u).val t).val.snd x - epsilon) 0)
      (fun v : d.X => ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        (v.val t).val.fst.val.snd x = if epsilon < ((a-u).val t).val.snd x then
          ((a-u).val t).val.fst.val.snd x else 0)
    · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_test_exists d (a-u) epsilon he
    · intro v hv
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_test_values d (a-u) v epsilon he hv
    · intro v hv
      exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_source_level_test_gradients d (a-u) v epsilon he hv

end Wiener.Resolutivity.Obstacle
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.LevelTestFromCappedEvolution
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.Joint
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

private theorem c9SelectStep1Clauses {A B : Type*}
    {P Q R S T U V W : A → B → Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ S a b ∧ T a b ∧ U a b ∧ V a b ∧ W a b) :
    ∃ a b, P a b ∧ Q a b ∧ R a b ∧ T a b ∧ W a b := by
  obtain ⟨a, b, hP, hQ, hR, _hS, hT, _hU, _hV, hW⟩ := h
  exact ⟨a, b, hP, hQ, hR, hT, hW⟩

/-- The barrier and capped-reaction bounds for every source solution. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C9_penalty_barrier
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hP : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      P u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val t) x)
    (hG : ∀ u, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      G u (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val t) x)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hC7 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c7SolutionData d P G epsilon u du U) :
    (∀ᵐ y ∂(volume.restrict d.Q),
      P u y ≥ d.psiExtension y - epsilon) ∧
      (∀ᵐ y ∂(volume.restrict d.Q),
        0 ≤ -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) ≤
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ∧
        -epsilon * max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 ≤
          -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ∧
        -(PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P u y - d.psiExtension y)) * (P u y - d.psiExtension y) ≤ 0) := by
  exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_capped_penalty_step2_joint d epsilon hepsilon P hP G hG u
    (Wiener.Resolutivity.Obstacle.c9SelectStep1Clauses
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C9_step1_of_c7 d P G hP hG epsilon hepsilon u du U hC7))

end Wiener.Resolutivity.Obstacle
end

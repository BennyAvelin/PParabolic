/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheTraceMintyBridgeOperator
import PParabolic.Obstacle.Shifted.RotheSourceTimeOperator
import PParabolic.Obstacle.Shifted.RotheSourceOperatorUnique
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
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
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceXSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualAdd PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodSourceDualSpace

/-- There is a unique continuous monotone source operator with the stated
almost-everywhere time formula. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_rothe_source_time_operator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ F : d.X → d.XStar,
      (∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
          (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t)) ∧
      Continuous F ∧
      (∀ u v : d.X,
        0 ≤ ∫ t, (F u - F v).1 t ((u-v).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
      ∀ G : d.X → d.XStar,
        (∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
            (G u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t)) → G = F := by
  let hEmbedding := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T
  let P := Classical.choose hEmbedding
  have hP := Classical.choose_spec hEmbedding
  let F : d.X → d.XStar := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator d epsilon he P
  have hformula : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht (u.1 t) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheProductSourceOperator_commonTime d epsilon he P hP
  refine ⟨F, hformula, ?_, ?_, ?_⟩
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceOperator_continuous d epsilon he F hformula
  · exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceOperator_monotone d epsilon he F hformula
  · intro G hG
    exact PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rothe_source_operator_unique d epsilon he G F hG hformula
end Wiener.Resolutivity.Obstacle
end

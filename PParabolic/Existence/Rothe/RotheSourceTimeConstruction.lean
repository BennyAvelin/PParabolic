/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceOperatorUnique
public import PParabolic.Existence.Rothe.RotheSourceTimeOperator
public import PParabolic.Existence.Rothe.RotheTraceMintyBridgeOperator
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.TimeEmbedding
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Construct the continuous monotone source-time operator and prove uniqueness. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Wiener.Existence.Rothe

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionVNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionDualAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionXAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionXSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V inferInstance p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionVNormed d) ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionVSpace d)
    ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionXStarAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionDualAdd d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionXStarSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionDualAdd d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.sourceTimeConstructionDualSpace d) ⟨p.dual.q_one_lt.le⟩

/-- There is a unique continuous monotone source-time operator with the
common-time formula. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.exists_rothe_source_time_operator {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ F : d.X → d.XStar,
      (∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
          (F u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t)) ∧
      Continuous F ∧
      (∀ u v : d.X,
        0 ≤ ∫ t, (F u - F v).1 t ((u-v).1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) ∧
      ∀ G : d.X → d.XStar,
        (∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
            (G u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t)) → G = F := by
  let hEmbedding := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceTimePValue_embedding p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Existence.Rothe.domain_bounded d) d.T
  let P := Classical.choose hEmbedding
  have hP := Classical.choose_spec hEmbedding
  let F : d.X → d.XStar := PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator d epsilon he P
  have hformula : ∀ u : d.X, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d,
        (F u).1 t = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht (u.1 t) :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheProductSourceOperator_commonTime d epsilon he P hP
  refine ⟨F, hformula, ?_, ?_, ?_⟩
  · exact PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperator_continuous d epsilon he F hformula
  · exact PParabolic.Existence.Internal.Existence.Rothe.rotheSourceOperator_monotone d epsilon he F hformula
  · intro G hG
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_source_operator_unique d epsilon he G F hG hformula

end Wiener.Existence.Rothe
end

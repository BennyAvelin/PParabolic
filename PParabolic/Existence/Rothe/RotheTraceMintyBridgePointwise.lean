/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerCellContinuity
public import PParabolic.Existence.Rothe.EulerScheme
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Pointwise properties of the abstract source operator on common good times. -/

@[expose] public section
noncomputable section
open Wiener.Resolutivity.Obstacle
namespace Wiener.Existence.Rothe

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheValidTimeVNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheValidTimeVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheValidTimeDualNormed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheValidTimeDualSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ (StrongDual ℝ d.V) :=
  PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace d

/-- The abstract source operator on a time carrying its common-good-time witness. -/
noncomputable def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v : d.V) : StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v

/-- Continuity of the source operator at each time with its common-good-time witness. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) :
    Continuous (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime d epsilon he t ht) := by
  change Continuous (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht)
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_continuous d epsilon he t ht

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime_monotone {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime d) (v w : d.V) :
    0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime d epsilon he t ht v -
      PParabolic.Existence.Internal.Existence.Rothe.rotheCommonSourceBAtValidTime d epsilon he t ht w) (v-w) := by
  change 0 ≤ (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht v -
    PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime d epsilon he t ht w) (v-w)
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_monotone d epsilon he t ht v w

end Wiener.Existence.Rothe
end

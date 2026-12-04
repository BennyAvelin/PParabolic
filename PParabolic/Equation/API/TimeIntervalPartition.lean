/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.FunctionSpaces

/-- A finite ordered partition of the actual closed interval. -/
structure TimeIntervalPartition (b T : ℝ) where
  count : ℕ
  count_pos : 0 < count
  point : Fin (count+1) → ℝ
  strictMono_point : StrictMono point
  first : point 0 = b
  last : point (Fin.last count) = T

end PParabolic.FunctionSpaces

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Analysis.AveragedSuperposition
public import PParabolic.Analysis.BoundedSuperposition
public import PParabolic.Equation.API.TimeIntervalPartition

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Equation.Reaction
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- Freeze the state at the outer time and average only the coefficient time. -/
def frozenPartitionAverage
    {Y : Type*} {b T : ℝ} (P : TimeIntervalPartition b T)
    (f : Y → Time b T → ℝ → ℝ) (z : Y × Time b T → ℝ)
    (y : Y × Time b T) : ℝ :=
  ∑ k : Fin P.count,
    if y.2.val ∈ Ioc (P.point k.castSucc) (P.point k.succ) then
      (∫ s, f y.1 s (z y) ∂(timeMeasure b T).restrict
        {s | s.val ∈ Ioc (P.point k.castSucc) (P.point k.succ)}) /
          (P.point k.succ-P.point k.castSucc)
    else 0

end PParabolic.Equation.Reaction

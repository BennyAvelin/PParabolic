/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasInitialTraceAtLeast

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- The initial lower trace for extended-valued data is read after clipping at
b. Under nonnegativity on the cylinder the clipped values are finite. -/
def HasComparisonInitialTraceAtLeast {n : ℕ} (x0 : Space n) (R b s S : ℝ)
    (v : Space n × ℝ → EReal) : Prop :=
  HasInitialTraceAtLeast x0 R b s S
    (fun z => (min (v z) (b : EReal)).toReal)

end PParabolic

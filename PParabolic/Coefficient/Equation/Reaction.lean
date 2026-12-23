/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Equation.MixedSlab
public import PParabolic.Coefficient.Comparison.FittedGeometry

/-!
Defines `reactionSource` and the auxiliary predicate `SolvesDataReaction` with
spatial and initial zero traces. The bounded-source data estimates use
`localEssentialOscillation`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces.Evolution

variable {n : ℕ}

/-- The bounded source recovered from the B.2 reaction equation. -/
noncomputable def reactionSource (G F : Space n × ℝ → ℝ) (parameter : ℝ) : Space n × ℝ → ℝ :=
  fun z => (G z - F z) / parameter

/-- The B.2 auxiliary problem with its actual spatial and bottom zero traces. -/
def SolvesDataReaction {p : Exponent} {D : Set (Space n)} {hD : IsOpen D}
    {b c : ℝ} (hbc : b < c) (A : StructureOperator n)
    (G : Space n × ℝ → ℝ) (parameter : ℝ) (W : CorrectionSlab p hD b c) : Prop :=
  W.path (initialTime hbc) = 0 ∧ MixedSlabBalance W A 0 0 (fun z => G z / parameter) parameter⁻¹

/-- The essential oscillation of a real function on the ambient restricted measure. -/
noncomputable def localEssentialOscillation (U : Set (Space n × ℝ))
    (F : Space n × ℝ → ℝ) : ℝ :=
  essSup F (volume.restrict U) - essInf F (volume.restrict U)

end PParabolic.Coefficient.Internal

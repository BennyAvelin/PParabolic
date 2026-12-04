/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Equation.Weak.ForcedEnergyEquation

/-! The weak forced equation with the named energy exponent guard. -/

@[expose] public section

open Set

noncomputable section

/-- The weak forced equation with the named energy exponent guard. -/
def PParabolic.IsWeakForcedSolution :
    {n : ℕ} →
    (hn : 2 ≤ n) →
    (p : PParabolic.Exponent) →
    {D : Set (PParabolic.Space n)} →
    (ho : IsOpen D) →
    (hb : Bornology.IsBounded D) →
    PParabolic.IsEnergyExponent n p →
    {b T : ℝ} →
    (PParabolic.Space n × ↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ℝ) →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ↥(PParabolic.Sobolev p ho)) →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) →
    Prop :=
  @PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation

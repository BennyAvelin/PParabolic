/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Equation.Evolution.Equation

/-! Evolution witnesses and Cauchy–Dirichlet solutions with the energy exponent guard. -/

@[expose] public section

open Set

noncomputable section

/-- A source evolution witness with the named energy exponent guard. -/
def PParabolic.Equation.Evolution.IsEvolutionWitness :
    {n : ℕ} →
    (hn : 2 ≤ n) →
    (p : PParabolic.Exponent) →
    {D : Set (PParabolic.Space n)} →
    (ho : IsOpen D) →
    (hb : Bornology.IsBounded D) →
    PParabolic.IsEnergyExponent n p →
    {b T : ℝ} →
    (PParabolic.Space n → ↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ℝ → ℝ) →
    PParabolic.FunctionSpaces.Evolution.HPath D b T →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) →
    (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) →
    Prop :=
  @PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness

/-- A Cauchy–Dirichlet solution in the original source solution class. -/
def PParabolic.IsCauchyDirichletSolution :
    {n : ℕ} →
    2 ≤ n →
    (p : PParabolic.Exponent) →
    {D : Set (PParabolic.Space n)} →
    IsOpen D →
    Bornology.IsBounded D →
    PParabolic.IsEnergyExponent n p →
    {b T : ℝ} →
    b < T →
    ↥(PParabolic.FunctionSpaces.ValueLp D) →
    (PParabolic.Space n → ↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ℝ → ℝ) →
    PParabolic.FunctionSpaces.Evolution.HPath D b T →
    Prop :=
  @PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution

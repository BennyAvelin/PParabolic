/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Equation.Evolution.TruncationDissipativity

/-! Negation of Cauchy–Dirichlet solutions. -/

@[expose] public section

open Set
open PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Evolution

namespace PParabolic

/-- Negating a solution negates its initial value and reflects its reaction. -/
theorem IsCauchyDirichletSolution.neg
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {g : Space n → Time b T → ℝ → ℝ}
    (hp : IsEnergyExponent n p) (hbt : b < T)
    {u0 : ValueLp D} {u : HPath D b T}
    (h : IsCauchyDirichletSolution hn p ho hb hp hbt u0 g u) :
    IsCauchyDirichletSolution hn p ho hb hp hbt (-u0) (fun x t s => -g x t (-s)) (-u) :=
  Equation.Internal.Legacy.Evolution.IsEvolutionSolution.neg hp hbt h

end PParabolic

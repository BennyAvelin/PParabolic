/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Existence.CauchyDirichlet.Uniqueness

/-! Uniqueness in the source Cauchy–Dirichlet solution class. -/

@[expose] public section

open Set
open PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Evolution

namespace PParabolic

/-- Solutions with the same initial value and bounded nonincreasing reaction agree. -/
theorem IsCauchyDirichletSolution.eq
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
    {g : Space n → Time b T → ℝ → ℝ}
    (hp : IsEnergyExponent n p) (hbt : b < T)
    (hg : Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {q₀ : ValueLp D} {u₁ u₂ : HPath D b T}
    (h₁ : IsCauchyDirichletSolution hn p ho hb hp hbt q₀ g u₁)
    (h₂ : IsCauchyDirichletSolution hn p ho hb hp hbt q₀ g u₂) :
    u₁ = u₂ :=
  Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbt hg h₁ h₂

end PParabolic

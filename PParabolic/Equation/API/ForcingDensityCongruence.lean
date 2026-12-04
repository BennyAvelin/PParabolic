/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Equation.API.CauchyDirichletSolution
public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction

/-! Invariance of weak forced and Cauchy–Dirichlet solutions under almost everywhere changes
of the source density. -/

@[expose] public section

open Set

namespace PParabolic

open FunctionSpaces FunctionSpaces.Evolution

/-- Changing the source density almost everywhere preserves the weak forced equation. -/
theorem IsWeakForcedSolution.congr_density_ae
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {hp : IsEnergyExponent n p}
    {f g : Space n × Time b T → ℝ} {z : Time b T → Sobolev p ho}
    {d : Time b T → DirichletDual hn p ho hb}
    (h : IsWeakForcedSolution hn p ho hb hp f z d)
    (hfg : f =ᵐ[spaceTimeMeasure D b T] g) :
    IsWeakForcedSolution hn p ho hb hp g z d :=
  Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation.congr_density_ae h hfg

/-- Changing the source density almost everywhere preserves a Cauchy–Dirichlet solution. -/
theorem IsCauchyDirichletSolution.congr_density_ae
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {hp : IsEnergyExponent n p} {hbt : b < T}
    {f g : Space n × Time b T → ℝ} {u₀ : ValueLp D} {P : HPath D b T}
    (h : IsCauchyDirichletSolution hn p ho hb hp hbt u₀ (fun x t _ => f (x,t)) P)
    (hfg : f =ᵐ[spaceTimeMeasure D b T] g) :
    IsCauchyDirichletSolution hn p ho hb hp hbt u₀ (fun x t _ => g (x,t)) P :=
  Equation.Internal.Legacy.Evolution.IsEvolutionSolution.congr_density_ae h hfg

end PParabolic

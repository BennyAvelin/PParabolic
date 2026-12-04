/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle

/-! Negation of weak solutions with zero forcing. -/

@[expose] public section

open Set
open PParabolic.FunctionSpaces.Evolution

namespace PParabolic

/-- Negating the profile and its time derivative preserves the zero-forcing equation. -/
theorem IsWeakForcedSolution.neg_zero
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : IsEnergyExponent n p} {a b : ℝ}
    {s : Time a b → Sobolev p hD}
    {du : Time a b → DirichletDual hn p hD hb}
    (h : IsWeakForcedSolution hn p hD hb hp (fun _ => 0) s du) :
    IsWeakForcedSolution hn p hD hb hp (fun _ => 0) (fun t => -s t) (fun t => -du t) :=
  Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation.neg_zero h

end PParabolic

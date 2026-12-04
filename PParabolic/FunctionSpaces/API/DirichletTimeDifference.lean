/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Existence.Rothe.Variational.EulerDual

/-! The time-difference linear form with the named energy guard. -/

@[expose] public section

open Set

noncomputable section

/-- The time-difference linear form with the named energy guard. -/
def PParabolic.FunctionSpaces.DirichletSpace.timeDifferenceLinear :
    {n : ℕ} →
    {hn : 2 ≤ n} →
    {p : PParabolic.Exponent} →
    {D : Set (PParabolic.Space n)} →
    {ho : IsOpen D} →
    {hb : Bornology.IsBounded D} →
    PParabolic.IsEnergyExponent n p →
    ℝ →
    ↥(PParabolic.FunctionSpaces.ValueLp D) →
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] ℝ :=
  @PParabolic.Existence.Internal.Legacy.DirichletSpace.timeDifferenceLinear

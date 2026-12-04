/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach

/-! The Dirichlet value embedding with the named energy exponent guard. -/

@[expose] public section

open PParabolic

/-- The continuous Dirichlet embedding into real L² in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → IsEnergyExponent n p →
      FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] FunctionSpaces.ValueLp D :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap

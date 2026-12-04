/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore

/-! The Dirichlet-to-dual map with the named energy exponent guard. -/

@[expose] public section

open PParabolic

/-- Pull back the real L² inner product to the Dirichlet dual in the energy range. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.hToDual :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → IsEnergyExponent n p →
      FunctionSpaces.ValueLp D →L[ℝ] StrongDual ℝ (FunctionSpaces.DirichletSpace hn p ho hb) :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual

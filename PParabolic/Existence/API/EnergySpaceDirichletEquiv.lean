/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Existence.Rothe.Variational.EulerDirichlet

/-! The energy-space and Dirichlet-space equivalence with the named energy guard. -/

@[expose] public section

open Set

noncomputable section

/-- The energy-space and Dirichlet-space equivalence with the named energy guard. -/
def PParabolic.Existence.energySpaceDirichletEquiv :
    {n : ℕ} →
    (hn : 2 ≤ n) →
    {D : Set (PParabolic.Space n)} →
    (ho : IsOpen D) →
    (hb : Bornology.IsBounded D) →
    (p : PParabolic.Exponent) →
    PParabolic.IsEnergyExponent n p →
    PParabolic.FunctionSpaces.EnergySpace p D ≃ PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  @PParabolic.Existence.Internal.Legacy.energySpaceDirichletEquiv

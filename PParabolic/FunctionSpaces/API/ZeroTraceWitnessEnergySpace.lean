/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceCorrespondence

/-! The energy-space view of zero-trace Sobolev witnesses. -/

@[expose] public section

open scoped ENNReal

/-- Regard a zero-trace Sobolev witness as an energy-space element. -/
noncomputable def PParabolic.FunctionSpaces.EnergySpace.ofZeroTrace
    : {n : ℕ} →
      2 ≤ n →
      {D : Set (PParabolic.Space n)} →
      IsOpen D →
      Bornology.IsBounded D →
      (p : PParabolic.Exponent) →
      PParabolic.IsEnergyExponent n p →
      PParabolic.FunctionSpaces.W10pFunction D p.q →
      PParabolic.FunctionSpaces.EnergySpace p D :=
  @PParabolic.FunctionSpaces.Internal.Legacy.EnergySpace.ofZeroTrace

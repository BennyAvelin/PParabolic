/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.Sobolev.Energy.SourceSpaces

/-! The energy-space view of zero-trace classes in the energy exponent range. -/

@[expose] public section

open scoped ENNReal

/-- Regard a zero-trace class as an energy-space element in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.ZeroTraceClass.toEnergySpace
    : {n : ℕ} →
      2 ≤ n →
      {D : Set (PParabolic.Space n)} →
      (hD : IsOpen D) →
      Bornology.IsBounded D →
      (p : PParabolic.Exponent) →
      PParabolic.IsEnergyExponent n p →
      ↥(PParabolic.FunctionSpaces.ZeroTraceClass p hD) →
      PParabolic.FunctionSpaces.EnergySpace p D :=
  @PParabolic.FunctionSpaces.Internal.Legacy.ZeroTraceClass.toEnergySpace

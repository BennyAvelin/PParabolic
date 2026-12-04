/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy

/-! Energy witnesses and lateral agreement in the energy exponent range. -/

@[expose] public section

open scoped ENNReal

/-- A full energy witness with the energy exponent range stated explicitly. -/
noncomputable def PParabolic.FunctionSpaces.Evolution.IsEnergyWitness
    : {n : ℕ} →
      (hn : 2 ≤ n) →
      (p : PParabolic.Exponent) →
      {D : Set (PParabolic.Space n)} →
      (ho : IsOpen D) →
      (hb : Bornology.IsBounded D) →
      PParabolic.IsEnergyExponent n p →
      {b T : ℝ} →
      PParabolic.FunctionSpaces.Evolution.HPath D b T →
      (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → ↥(PParabolic.Sobolev p ho)) →
      (↑(PParabolic.FunctionSpaces.Evolution.Time b T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) →
      Prop :=
  @PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness

/-- Lateral agreement of energy paths in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.Evolution.HasLateralAgreement
    : {n : ℕ} →
      2 ≤ n →
      (p : PParabolic.Exponent) →
      {D : Set (PParabolic.Space n)} →
      IsOpen D →
      Bornology.IsBounded D →
      PParabolic.IsEnergyExponent n p →
      {b T : ℝ} →
      PParabolic.FunctionSpaces.Evolution.HPath D b T →
      PParabolic.FunctionSpaces.Evolution.HPath D b T →
      Prop :=
  @PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement


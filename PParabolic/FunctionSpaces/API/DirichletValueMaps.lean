/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletSpace

/-! Value maps for the Dirichlet space in the energy exponent range. -/

@[expose] public section

open scoped ENNReal

/-- The Dirichlet value map as a real linear map in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toValueLinear
    : {n : ℕ} →
      {hn : 2 ≤ n} →
      {p : PParabolic.Exponent} →
      {D : Set (PParabolic.Space n)} →
      {ho : IsOpen D} →
      {hb : Bornology.IsBounded D} →
      PParabolic.IsEnergyExponent n p →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ] ↥(PParabolic.FunctionSpaces.ValueLp D) :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear

/-- The L² value class of a Dirichlet function in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toValueLp
    : {n : ℕ} →
      {hn : 2 ≤ n} →
      {p : PParabolic.Exponent} →
      {D : Set (PParabolic.Space n)} →
      {ho : IsOpen D} →
      {hb : Bornology.IsBounded D} →
      PParabolic.IsEnergyExponent n p →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →
      ↥(PParabolic.FunctionSpaces.ValueLp D) :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp


/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletHigher

/-! Higher Dirichlet value embeddings with the named energy exponent guard. -/

@[expose] public section

open PParabolic

/-- The higher Sobolev exponent depends only on the dimension and the energy exponent. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.higherExponent {n : ℕ}
    (p : Exponent) (_hp : IsEnergyExponent n p) : ℝ :=
  PParabolic.FunctionSpaces.Internal.higherSobolevExponent n p

/-- The continuous higher-integrability embedding in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toHigherContinuousLinearMap
    {n : ℕ} {hn : 2 ≤ n} {p : Exponent} {D : Set (Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (hp : IsEnergyExponent n p) :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherContinuousLinearMap
    n hn p D ho hb hp

/-- The higher-integrability value retains the scalar almost-everywhere class. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toHigherLp :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → (hp : IsEnergyExponent n p) →
      FunctionSpaces.DirichletSpace hn p ho hb →
        MeasureTheory.Lp ℝ
          (ENNReal.ofReal (FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp))
          (FunctionSpaces.spatialMeasure D) :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLp

/-- The higher-integrability value map is real linear in the energy exponent range. -/
noncomputable def PParabolic.FunctionSpaces.DirichletSpace.toHigherLinear :
    {n : ℕ} → {hn : 2 ≤ n} → {p : Exponent} → {D : Set (Space n)} →
      {ho : IsOpen D} → {hb : Bornology.IsBounded D} → (hp : IsEnergyExponent n p) →
      FunctionSpaces.DirichletSpace hn p ho hb →ₗ[ℝ]
        MeasureTheory.Lp ℝ
          (ENNReal.ofReal (FunctionSpaces.Internal.Legacy.DirichletSpace.higherExponent hn p hp))
          (FunctionSpaces.spatialMeasure D) :=
  @PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toHigherLinear

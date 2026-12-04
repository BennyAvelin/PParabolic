/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.Analysis.Ehrling
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletCompactness
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandCore
public import PParabolic.Analysis.EuclideanMidpointCauchy
public import PParabolic.Analysis.LipschitzBoundary
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import PParabolic.Analysis.QuadraticMidpointCauchy
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace


/-! Ehrling's estimate for the original Dirichlet space. Both compactness of
the canonical V-to-H map and injectivity of the canonical H-to-V-star map
-/

public section

namespace Wiener.DirichletSpace

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The original source Ehrling inequality, with its constant before all V
states and the prescribed epsilon as the exact coefficient of the V norm. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.exists_ehrling_constant
    (hp : PParabolic.IsEnergyExponent n p) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)‖ ≤ ε * ‖v‖ + C * ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp))‖ := by
  exact PParabolic.Analysis.Internal.exists_ehrling_constant_of_isCompactOperator
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp)
    (PParabolic.FunctionSpaces.DirichletSpace.isCompactOperator_toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) hp) (PParabolic.FunctionSpaces.DirichletSpace.hToDual_injective (hn := hn) (ho := ho) (hb := hb) hp) ε hε

end Wiener.DirichletSpace

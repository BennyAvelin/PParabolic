/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.Reaction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Wiener
end Wiener


/-! The literal weak Euler equation on the value/gradient class carrier. -/

@[expose] public section

open MeasureTheory

namespace Wiener

/-- The Euclidean p-flux. At the origin the product gives the zero vector. -/
noncomputable def _root_.PParabolic.Equation.pFlux {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n) : PParabolic.HilbertVec n :=
  ‖x‖ ^ (p.val - 2) • x

/-- The statement that the weak Euler identity holds for every zero-trace energy
test. Integrability follows from the reaction and carrier hypotheses. -/
def _root_.PParabolic.Equation.Internal.SatisfiesEulerEquation {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ) (w : PParabolic.FunctionSpaces.EnergySpace p D) : Prop :=
  ∀ v : PParabolic.FunctionSpaces.EnergySpace p D,
    h⁻¹ * inner ℝ (w.value - q) v.value +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradient x)) (v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f x (w.value x) * v.value x ∂PParabolic.FunctionSpaces.spatialMeasure D

@[simp] theorem _root_.PParabolic.Equation.Internal.pFlux_zero {n : ℕ} (p : PParabolic.Exponent) : PParabolic.Equation.pFlux p (0 : PParabolic.HilbertVec n) = 0 := by
  simp only [PParabolic.Equation.pFlux, smul_zero]

end Wiener

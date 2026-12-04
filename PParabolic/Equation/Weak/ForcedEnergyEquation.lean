/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! The forced p-Laplace equation on full Sobolev profiles. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Replacement
open Wiener.Evolution
/-- All spatial tests satisfy the forced equation on one common full-measure time set. -/
def _root_.PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) : Prop :=
  ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    d t φ + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (φ.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) x ∂PParabolic.FunctionSpaces.spatialMeasure D
end Wiener.Replacement
end

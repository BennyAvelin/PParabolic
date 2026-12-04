/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.NullMeasurable
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Full Sobolev profiles and literal energy class membership without a trace restriction. -/
@[expose] public section
open MeasureTheory
noncomputable section
namespace Wiener.Evolution
/-- Full W1p membership, shared H values, and the original V-star derivative. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) : Prop :=
  MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
  MemLp d (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (z t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) ∧
  PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d

/-- The difference has an actual Bochner Dirichlet profile with the same H values. -/
def _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (v u : PParabolic.FunctionSpaces.Evolution.HPath D b T) : Prop :=
  ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) = PParabolic.FunctionSpaces.Evolution.HPath.interior v t - PParabolic.FunctionSpaces.Evolution.HPath.interior u t
end Wiener.Evolution
end

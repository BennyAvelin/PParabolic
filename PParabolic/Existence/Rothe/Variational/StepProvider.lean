/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.Rothe.Variational.EquationRepresentation
public import PParabolic.Existence.Rothe.Variational.PairingIntegrability
public import PParabolic.Existence.Rothe.Variational.StepMinimizer
public import PParabolic.Existence.Rothe.Variational.FunctionalVariation
public import PParabolic.Existence.Rothe.Variational.Uniqueness
namespace Wiener
end Wiener
namespace Wiener.Euler
end Wiener.Euler
namespace Wiener.Euler.StepProvider
end Wiener.Euler.StepProvider


public section

namespace Wiener.Euler.StepProvider

theorem _root_.PParabolic.Existence.Internal.Euler.StepProvider.exists_unique_euler_step
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (h : ℝ) (hh : 0 < h) (q : PParabolic.FunctionSpaces.ValueLp D)
    (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ)
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∃! w : PParabolic.FunctionSpaces.EnergySpace p D, PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f w := by
  have _sourceExponent := hp
  have _sourceBoundary := hDboundary
  let : NeZero n := ⟨by omega⟩
  let : MeasureTheory.IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  obtain ⟨w, hw⟩ := PParabolic.Existence.Internal.exists_step_minimizer hDopen hDbounded hh q hf
  have heq := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.satisfiesEulerEquation_of_minimizer (hf := hf) hDopen h q w hw)
  refine ⟨w, heq, ?_⟩
  intro z hz
  exact hz.unique hDopen hDbounded hh hf heq

end Wiener.Euler.StepProvider

public section

namespace Wiener

theorem _root_.PParabolic.Existence.Internal.exists_unique_euler_step
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (D : Set (PParabolic.Space n)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hDboundary : PParabolic.Analysis.HasLipschitzBoundary D)
    (h : ℝ) (hh : 0 < h) (q : PParabolic.FunctionSpaces.ValueLp D)
    (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ)
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∃! w : PParabolic.FunctionSpaces.EnergySpace p D, PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f w := by
  exact PParabolic.Existence.Internal.Euler.StepProvider.exists_unique_euler_step n hn p hp D hDopen hDbounded hDboundary h hh q M f hf

end Wiener

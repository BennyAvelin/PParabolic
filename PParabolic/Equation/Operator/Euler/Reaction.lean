/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.MeasureTheory.Measure.NullMeasurable
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction
namespace Wiener.IsCaratheodoryOn
end Wiener.IsCaratheodoryOn


/-! Literal Carathéodory, bound and monotonicity conditions of the Euler reaction. -/

@[expose] public section

open MeasureTheory

namespace Wiener

/-- Lebesgue-measurable spatial sections, with a.e. scalar continuity.
Null measurability uses the completed restricted measure, allowing the full
Lebesgue class of reaction data and imposing no condition outside D. -/
def _root_.PParabolic.Equation.Internal.IsCaratheodoryOn {n : ℕ} (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ → ℝ) : Prop :=
  (∀ s : ℝ, NullMeasurable (fun x => f x s) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Continuous (f x)

/-- Real-valued sections have the strong a.e. measurability needed by integration. -/
theorem _root_.PParabolic.Equation.Internal.IsCaratheodoryOn.aestronglyMeasurable_section {n : ℕ}
    {D : Set (PParabolic.Space n)} {f : PParabolic.Space n → ℝ → ℝ} (hf : PParabolic.Equation.Internal.IsCaratheodoryOn D f) (s : ℝ) :
    AEStronglyMeasurable (fun x => f x s) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (hf.1 s).aemeasurable.aestronglyMeasurable

/-- The statement that `f` is Carathéodory and, almost everywhere on `D`, is
bounded for every scalar and nonincreasing in that scalar. -/
def _root_.PParabolic.Equation.IsBoundedNonincreasingReaction {n : ℕ} (D : Set (PParabolic.Space n))
    (M : ℝ) (f : PParabolic.Space n → ℝ → ℝ) : Prop :=
  PParabolic.Equation.Internal.IsCaratheodoryOn D f ∧
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (∀ s : ℝ, |f x s| ≤ M) ∧ Antitone (f x)

/-- All scalar conditions may be used on the same full-measure spatial set. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions {n : ℕ}
    {D : Set (PParabolic.Space n)} {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      Continuous (f x) ∧ (∀ s : ℝ, |f x s| ≤ M) ∧ Antitone (f x) := by
  filter_upwards [hf.1.2, hf.2] with x hc hb
  exact ⟨hc, hb⟩

end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Equation.Operator.Euler.ReactionPairing
namespace Wiener
end Wiener


/-! Every integral in the Euler equation is finite under the source hypotheses. -/

@[expose] public section

open MeasureTheory

namespace Wiener

/-- The L² time-discretization pairing is integrable for arbitrary previous L² data. -/
theorem _root_.PParabolic.Existence.Internal.integrable_euler_value_pairing {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (q : PParabolic.FunctionSpaces.ValueLp D) (w v : PParabolic.FunctionSpaces.EnergySpace p D) :
    Integrable (fun x => ((w.value - q : PParabolic.FunctionSpaces.ValueLp D) x) * v.value x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
  (Lp.memLp (w.value - q)).integrable_mul (Lp.memLp v.value)

/-- The flux pairing is integrable for every energy test and every p>1. -/
theorem _root_.PParabolic.Existence.Internal.integrable_euler_flux_pairing {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (w v : PParabolic.FunctionSpaces.EnergySpace p D) :
    Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (w.gradient x)) (v.gradient x))
      (PParabolic.FunctionSpaces.spatialMeasure D) :=
  PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp w.gradient) (Lp.memLp v.gradient)

/-- Bounded geometry supplies the finite measure used for the bounded reaction.
No separate finite-measure premise is added to the source-facing theorem. -/
theorem _root_.PParabolic.Existence.Internal.integrable_euler_reaction_pairing {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hDbounded : Bornology.IsBounded D) {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (w v : PParabolic.FunctionSpaces.EnergySpace p D) :
    Integrable (fun x => f x (w.value x) * v.value x) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  exact (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.integrable_mul_energyValue (hf := hf) (Lp.aestronglyMeasurable w.value) v)

end Wiener

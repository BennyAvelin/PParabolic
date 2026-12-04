/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- First variation of the literal one-step functional. -/
module

public import PParabolic.Existence.Rothe.Variational.StepFunctional
public import PParabolic.Equation.Operator.Reaction.ReactionVariation
public import PParabolic.Equation.Operator.Euler.GradientVariation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.IsBoundedNonincreasingReaction
end Wiener.IsBoundedNonincreasingReaction


/-! Genuine minimizers of the admissible graph functional satisfy the weak Euler equation. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

/-- The quadratic value energy has the Hilbert-space first variation for arbitrary
previous L2 data and every real step parameter. -/
private theorem hasDerivAt_quadraticStepEnergy_line {n : ℕ} {D : Set (PParabolic.Space n)}
    (h : ℝ) (q u v : PParabolic.FunctionSpaces.ValueLp D) :
    HasDerivAt (fun t : ℝ => PParabolic.Existence.Internal.quadraticStepEnergy h q (u + t • v))
      (h⁻¹ * inner ℝ (u - q) v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => u + t • v - q) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u).sub_const q
  have hd := hline.norm_sq.div_const (2 * h)
  convert! hd using 1
  simp only [zero_smul, add_zero, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem gradient_energy_line_eq {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (g v : PParabolic.FunctionSpaces.GradientLp p D) (t : ℝ) :
    (∫ x, ‖(g + t • v) x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val =
      ∫ x, ‖g x + t • v x‖ ^ p.val / p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add g (t • v), Lp.coeFn_smul t v] with x hx hy
  rw [hx, Pi.add_apply, hy, Pi.smul_apply]

/-- The literal one-step functional is differentiable along every admissible
linear variation. All three derivatives come from the actual carrier data. -/
private theorem IsBoundedNonincreasingReaction.hasDerivAt_stepFunctional_line
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (hD : IsOpen D)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (w v : PParabolic.FunctionSpaces.EnergySpace p D) :
    HasDerivAt (fun t : ℝ =>
      PParabolic.Existence.Internal.stepFunctional p h q f (PParabolic.FunctionSpaces.EnergySpace.add hD w (PParabolic.FunctionSpaces.EnergySpace.smul t v)))
      (h⁻¹ * inner ℝ (w.value - q) v.value +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradient x)) (v.gradient x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          ∫ x, f x (w.value x) * v.value x ∂PParabolic.FunctionSpaces.spatialMeasure D) 0 := by
  have hq := hasDerivAt_quadraticStepEnergy_line h q w.value v.value
  have hg := PParabolic.Equation.Internal.hasDerivAt_integral_gradient_energy p
    (Lp.memLp w.gradient) (Lp.memLp v.gradient)
  have hr := (PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.hasDerivAt_reactionEnergy_line (hf := hf) w.value v.value)
  have hline : (fun t : ℝ =>
      PParabolic.Existence.Internal.stepFunctional p h q f (PParabolic.FunctionSpaces.EnergySpace.add hD w (PParabolic.FunctionSpaces.EnergySpace.smul t v))) =
      (fun t : ℝ => PParabolic.Existence.Internal.quadraticStepEnergy h q (w.value + t • v.value) +
        (∫ x, ‖w.gradient x + t • v.gradient x‖ ^ p.val / p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          PParabolic.Equation.Internal.reactionEnergy f (w.value + t • v.value)) := by
    funext t
    simp only [PParabolic.Existence.Internal.stepFunctional, PParabolic.FunctionSpaces.EnergySpace.value_add, PParabolic.FunctionSpaces.EnergySpace.value_smul,
      PParabolic.FunctionSpaces.EnergySpace.gradient_add, PParabolic.FunctionSpaces.EnergySpace.gradient_smul]
    rw [gradient_energy_line_eq]
    rfl
  rw [hline]
  exact (hq.add hg).sub hr

/-- A genuine global minimizer on the admissible value/gradient graph satisfies
the exact weak Euler equation, by scalar Fermat along admissible variations. -/
theorem _root_.PParabolic.Equation.IsBoundedNonincreasingReaction.Internal.satisfiesEulerEquation_of_minimizer
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] {M : ℝ} {f : PParabolic.Space n → ℝ → ℝ}
    (hf : PParabolic.Equation.IsBoundedNonincreasingReaction D M f) (hD : IsOpen D)
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (w : PParabolic.FunctionSpaces.EnergySpace p D)
    (hw : ∀ z : PParabolic.FunctionSpaces.EnergySpace p D, PParabolic.Existence.Internal.stepFunctional p h q f w ≤ PParabolic.Existence.Internal.stepFunctional p h q f z) :
    PParabolic.Equation.Internal.SatisfiesEulerEquation p D h q f w := by
  intro v
  let line : ℝ → PParabolic.FunctionSpaces.EnergySpace p D := fun t =>
    PParabolic.FunctionSpaces.EnergySpace.add hD w (PParabolic.FunctionSpaces.EnergySpace.smul t v)
  have hzero : line 0 = w := by
    apply PParabolic.FunctionSpaces.EnergySpace.ext
    · simp only [line, PParabolic.FunctionSpaces.EnergySpace.value_add, PParabolic.FunctionSpaces.EnergySpace.value_smul, zero_smul, add_zero]
    · simp only [line, PParabolic.FunctionSpaces.EnergySpace.gradient_add, PParabolic.FunctionSpaces.EnergySpace.gradient_smul, zero_smul, add_zero]
  have hmin : IsLocalMin (fun t : ℝ => PParabolic.Existence.Internal.stepFunctional p h q f (line t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change PParabolic.Existence.Internal.stepFunctional p h q f (line 0) ≤ PParabolic.Existence.Internal.stepFunctional p h q f (line t)
    rw [hzero]
    exact hw (line t)
  have heq := hmin.hasDerivAt_eq_zero ((Wiener.IsBoundedNonincreasingReaction.hasDerivAt_stepFunctional_line (hf := hf) hD h q w v))
  exact sub_eq_zero.mp heq

end Wiener

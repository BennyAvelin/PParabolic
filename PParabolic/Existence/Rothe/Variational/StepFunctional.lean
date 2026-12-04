/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
public import PParabolic.Existence.Rothe.Variational.QuadraticEnergy
public import PParabolic.Existence.Rothe.Variational.GradientMidpoint
public import PParabolic.FunctionSpaces.Sobolev.Energy.SpaceOperations
namespace Wiener
end Wiener


/-! The literal one-step functional, with its quadratic and Euclidean gradient terms. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Wiener

/-- The one-step Euler functional on the actual zero-trace gradient/value graph. -/
noncomputable def _root_.PParabolic.Existence.Internal.stepFunctional {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ) (z : PParabolic.FunctionSpaces.EnergySpace p D) : ℝ :=
  PParabolic.Existence.Internal.quadraticStepEnergy h q z.value +
    (∫ x, ‖z.gradient x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val -
      ∫ x, PParabolic.Equation.Internal.reactionPrimitive f x (z.value x) ∂PParabolic.FunctionSpaces.spatialMeasure D

/-- The admissible zero graph has exactly the previous-data quadratic energy. -/
private theorem stepFunctional_zero {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) (f : PParabolic.Space n → ℝ → ℝ) :
    PParabolic.Existence.Internal.stepFunctional p h q f (PParabolic.FunctionSpaces.EnergySpace.zero p D) = ‖q‖ ^ 2 / (2 * h) := by
  have hgrad : (∫ x, ‖(0 : PParabolic.FunctionSpaces.GradientLp p D) x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    have heq : (fun x => ‖(0 : PParabolic.FunctionSpaces.GradientLp p D) x‖ ^ p.val) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      simp only [hx, Pi.zero_apply, norm_zero, Real.zero_rpow p.pos.ne']
    rw [integral_congr_ae heq]; simp only [Pi.zero_apply, integral_zero]
  have hreaction : (∫ x, PParabolic.Equation.Internal.reactionPrimitive f x ((0 : PParabolic.FunctionSpaces.ValueLp D) x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    have heq : (fun x => PParabolic.Equation.Internal.reactionPrimitive f x ((0 : PParabolic.FunctionSpaces.ValueLp D) x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      simp only [hx, Pi.zero_apply, PParabolic.Equation.Internal.reactionPrimitive_zero]
    rw [integral_congr_ae heq]; simp only [Pi.zero_apply, integral_zero]
  simp only [PParabolic.Existence.Internal.stepFunctional, PParabolic.FunctionSpaces.EnergySpace.value_zero, PParabolic.FunctionSpaces.EnergySpace.gradient_zero,
    hgrad, hreaction, PParabolic.Existence.Internal.quadraticStepEnergy, zero_sub, norm_neg, zero_div, add_zero, sub_zero]

/-- The literal integrated gradient energy is the power of the actual Euclidean Lp norm. -/
theorem _root_.PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (g : PParabolic.FunctionSpaces.GradientLp p D) :
    (∫ x, ‖g x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) = ‖g‖ ^ p.val := by
  have h := PParabolic.Existence.Internal.gradient_lp_norm_rpow_sub_eq_integral p g 0
  rw [sub_zero] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
  simp only [hx, Pi.zero_apply, sub_zero]

/-- Strong Euclidean Lp convergence gives convergence of the integrated gradient energy. -/
theorem _root_.PParabolic.Existence.Internal.tendsto_gradient_energy {ι : Type*} {l : Filter ι} {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {g : ι → PParabolic.FunctionSpaces.GradientLp p D} {G : PParabolic.FunctionSpaces.GradientLp p D}
    (hg : Tendsto g l (𝓝 G)) :
    Tendsto (fun k => ∫ x, ‖g k x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) l
      (𝓝 (∫ x, ‖G x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  simp_rw [PParabolic.Existence.Internal.gradient_energy_eq_norm_rpow]
  exact ((Real.continuous_rpow_const p.pos.le).comp continuous_norm).tendsto G |>.comp hg

/-- The quadratic step energy is continuous in the actual scalar L2 value. -/
theorem _root_.PParabolic.Existence.Internal.continuous_quadraticStepEnergy {n : ℕ} {D : Set (PParabolic.Space n)}
    (h : ℝ) (q : PParabolic.FunctionSpaces.ValueLp D) : Continuous (PParabolic.Existence.Internal.quadraticStepEnergy h q) := by
  exact ((continuous_id.sub continuous_const).norm.pow 2).div_const (2 * h)

/-- The integrated normalized Euclidean midpoint defect is exactly the defect
 of the gradient part of the literal functional. -/
theorem _root_.PParabolic.Existence.Internal.gradient_energy_midpoint_identity {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (a b : PParabolic.FunctionSpaces.GradientLp p D) :
    ((∫ x, ‖a x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val +
        (∫ x, ‖b x‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val) / 2 -
      (∫ x, ‖((1 / 2 : ℝ) • (a + b) : PParabolic.FunctionSpaces.GradientLp p D) x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) / p.val =
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a x) (b x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have ha := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp a)
  have hb := PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp b)
  have heq : (∫ x, ‖((1 / 2 : ℝ) • (a + b) : PParabolic.FunctionSpaces.GradientLp p D) x‖ ^ p.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, ‖(1 / 2 : ℝ) • (a x + b x)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (a + b), Lp.coeFn_add a b]
      with x hs ha
    rw [hs, Pi.smul_apply, ha, Pi.add_apply]
  rw [heq]
  have hm' : Integrable (fun x => ‖(1 / 2 : ℝ) • (a x + b x)‖ ^ p.val)
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [Pi.smul_apply, Pi.add_apply] using!
      PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p
        (((Lp.memLp a).add (Lp.memLp b)).const_smul (1 / 2 : ℝ))
  have hab : Integrable (fun x =>
      (‖a x‖ ^ p.val / p.val + ‖b x‖ ^ p.val / p.val) / 2) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [Pi.add_apply] using!
      ((ha.div_const p.val).add (hb.div_const p.val)).div_const 2
  simp only [PParabolic.Analysis.Internal.euclideanMidpointDefect, PParabolic.Analysis.Internal.euclideanPEnergy]
  rw [integral_sub hab (hm'.div_const p.val), integral_div,
    integral_add (ha.div_const p.val) (hb.div_const p.val), integral_div, integral_div,
    integral_div]

end Wiener

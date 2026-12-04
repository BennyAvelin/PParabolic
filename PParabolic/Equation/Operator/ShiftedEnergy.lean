/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.GradientVariation
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Analysis.NormalizedMidpoint
public import Mathlib.Analysis.Calculus.Gradient.Basic
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Literal rough-shift flux and Bregman energy. The measured carrier may be a
normalized space-time cell; the shift is kept inside every nonlinear expression.
These lemmas produce the integrability and first variation from actual Lp data. -/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener.Replacement

/-- The source operator `A(a + ξ) - A(a)`, before time averaging. -/
@[expose] noncomputable def _root_.PParabolic.Equation.Internal.Replacement.shiftedFlux {n : ℕ} (p : PParabolic.Exponent)
    (a ξ : PParabolic.HilbertVec n) : PParabolic.HilbertVec n := PParabolic.Equation.pFlux p (a + ξ) - PParabolic.Equation.pFlux p a

/-- The source normalized power Bregman integrand, before time averaging. -/
@[expose] noncomputable def _root_.PParabolic.Equation.Internal.Replacement.shiftedEnergy {n : ℕ} (p : PParabolic.Exponent)
    (a ξ : PParabolic.HilbertVec n) : ℝ :=
  PParabolic.Analysis.Internal.euclideanPEnergy p (a + ξ) - PParabolic.Analysis.Internal.euclideanPEnergy p a - inner ℝ (PParabolic.Equation.pFlux p a) ξ

@[simp] theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedFlux_zero {n : ℕ} (p : PParabolic.Exponent) (a : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftedFlux p a 0 = 0 := by simp only [PParabolic.Equation.Internal.Replacement.shiftedFlux, add_zero, sub_self]

@[simp] theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedEnergy_zero {n : ℕ} (p : PParabolic.Exponent) (a : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftedEnergy p a 0 = 0 := by
  simp only [PParabolic.Equation.Internal.Replacement.shiftedEnergy, add_zero, sub_self, inner_zero_right]

theorem _root_.PParabolic.Equation.Internal.Replacement.continuous_shiftedFlux {n : ℕ} (p : PParabolic.Exponent) (a : PParabolic.HilbertVec n) :
    Continuous (PParabolic.Equation.Internal.Replacement.shiftedFlux p a) :=
  ((PParabolic.Equation.Internal.continuous_pFlux p).comp (continuous_const.add continuous_id)).sub continuous_const

/-- Monotonicity uses the same unaveraged shift on both sides. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedFlux_monotone {n : ℕ} (p : PParabolic.Exponent) (a ξ η : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ - PParabolic.Equation.Internal.Replacement.shiftedFlux p a η) (ξ - η) := by
  have h := PParabolic.Equation.Internal.pFlux_monotone p (a + ξ) (a + η)
  simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using h

/-- Actual Lp fields produce a conjugate-integrable shifted flux. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.memLp_shiftedFlux {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {a ξ : α → PParabolic.HilbertVec n}
    (ha : MemLp a p.q μ) (hξ : MemLp ξ p.q μ) :
    MemLp (fun x => PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (ξ x)) (ENNReal.ofReal p.conjugate) μ :=
  (PParabolic.Equation.Internal.memLp_pFlux p (ha.add hξ)).sub (PParabolic.Equation.Internal.memLp_pFlux p ha)

/-- Hölder produces the shifted flux pairing on the actual measured carrier. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.integrable_shiftedFlux_inner
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {a ξ η : α → PParabolic.HilbertVec n}
    (ha : MemLp a p.q μ) (hξ : MemLp ξ p.q μ) (hη : MemLp η p.q μ) :
    Integrable (fun x => inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (ξ x)) (η x)) μ := by
  simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux, inner_sub_left, Pi.add_apply, Pi.sub_apply] using!
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (ha.add hξ) hη).sub (PParabolic.Equation.Internal.integrable_pFlux_inner p ha hη)

/-- Every term of the literal Bregman integrand is integrable from Lp data. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {a ξ : α → PParabolic.HilbertVec n}
    (ha : MemLp a p.q μ) (hξ : MemLp ξ p.q μ) :
    Integrable (fun x => PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (ξ x)) μ :=
  (((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (ha.add hξ)).div_const p.val).sub
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ha).div_const p.val)).sub
    (PParabolic.Equation.Internal.integrable_pFlux_inner p ha hξ)

/-- Exact midpoint cancellation of both affine terms, with the shift still
inside the two power arguments. -/
private theorem shiftedEnergy_midpoint {n : ℕ} (p : PParabolic.Exponent) (a ξ η : PParabolic.HilbertVec n) :
    (PParabolic.Equation.Internal.Replacement.shiftedEnergy p a ξ + PParabolic.Equation.Internal.Replacement.shiftedEnergy p a η) / 2 -
      PParabolic.Equation.Internal.Replacement.shiftedEnergy p a ((1 / 2 : ℝ) • (ξ + η)) =
      PParabolic.Analysis.Internal.euclideanMidpointDefect p (a + ξ) (a + η) := by
  have hm : a + (1 / 2 : ℝ) • (ξ + η) =
      (1 / 2 : ℝ) • ((a + ξ) + (a + η)) := by module
  simp only [PParabolic.Equation.Internal.Replacement.shiftedEnergy, PParabolic.Analysis.Internal.euclideanMidpointDefect, ← hm, inner_smul_right,
    inner_add_right]
  ring

/-- Averaging occurs after forming the Bregman integrand. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.integral_shiftedEnergy_midpoint
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {a ξ η : α → PParabolic.HilbertVec n}
    (ha : MemLp a p.q μ) (hξ : MemLp ξ p.q μ) (hη : MemLp η p.q μ) :
    ((∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (ξ x) ∂μ) +
      (∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (η x) ∂μ)) / 2 -
      (∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) ((1 / 2 : ℝ) • (ξ x + η x)) ∂μ) =
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p (a x + ξ x) (a x + η x) ∂μ := by
  have hi := ((PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p ha hξ).add
    (PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p ha hη)).div_const 2
  have hm := PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p ha ((hξ.add hη).const_smul (1 / 2 : ℝ))
  simp only [Pi.add_apply] at hi
  simp only [Pi.add_apply, Pi.smul_apply] at hm
  rw [← integral_add (PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p ha hξ)
    (PParabolic.Equation.Internal.Replacement.integrable_shiftedEnergy p ha hη), ← integral_div, ← integral_sub hi hm]
  exact integral_congr_ae (ae_of_all μ fun x => Wiener.Replacement.shiftedEnergy_midpoint p _ _ _)

/-- Integral decomposition into its three genuine integrable terms. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.integral_shiftedEnergy_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {a ξ : α → PParabolic.HilbertVec n}
    (ha : MemLp a p.q μ) (hξ : MemLp ξ p.q μ) :
    (∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (ξ x) ∂μ) =
      (∫ x, ‖a x + ξ x‖ ^ p.val / p.val ∂μ) -
      (∫ x, ‖a x‖ ^ p.val / p.val ∂μ) -
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (ξ x) ∂μ) := by
  have hi := (PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (ha.add hξ)).div_const p.val
  simp only [Pi.add_apply] at hi
  exact (integral_sub (hi.sub
    ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ha).div_const p.val))
    (PParabolic.Equation.Internal.integrable_pFlux_inner p ha hξ)).trans
    (congrArg (fun r : ℝ => r - ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (ξ x) ∂μ)
      (integral_sub hi ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p ha).div_const p.val)))

/-- Dominated first variation of the actual averaged shifted energy. No
continuity or boundedness of the shift is assumed. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.hasDerivAt_integral_shiftedEnergy
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    (p : PParabolic.Exponent) {a ξ η : α → PParabolic.HilbertVec n}
    (ha : MemLp a p.q μ) (hξ : MemLp ξ p.q μ) (hη : MemLp η p.q μ) :
    HasDerivAt (fun s : ℝ =>
      ∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (ξ x + s • η x) ∂μ)
      (∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (ξ x)) (η x) ∂μ) 0 := by
  let L : ℝ := ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (η x) ∂μ
  have hlin : HasDerivAt (fun s : ℝ =>
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (ξ x) ∂μ) + s * L) L 0 := by
    simpa only [one_mul, id_eq] using!
      ((hasDerivAt_id (0 : ℝ)).mul_const L).const_add _
  have hd := ((PParabolic.Equation.Internal.hasDerivAt_integral_gradient_energy p (ha.add hξ) hη).sub_const
    (∫ x, ‖a x‖ ^ p.val / p.val ∂μ)).sub hlin
  have heq (s : ℝ) : (∫ x, PParabolic.Equation.Internal.Replacement.shiftedEnergy p (a x) (ξ x + s • η x) ∂μ) =
      (∫ x, ‖(a x + ξ x) + s • η x‖ ^ p.val / p.val ∂μ) -
      (∫ x, ‖a x‖ ^ p.val / p.val ∂μ) -
      ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x)) (ξ x) ∂μ) + s * L) := by
    rw [PParabolic.Equation.Internal.Replacement.integral_shiftedEnergy_eq p (ξ := fun x => ξ x + s • η x) ha
      (hξ.add (hη.const_smul s))]
    simp only [← add_assoc, inner_add_right,
      inner_smul_right]
    rw [integral_add (PParabolic.Equation.Internal.integrable_pFlux_inner p ha hξ)
      ((PParabolic.Equation.Internal.integrable_pFlux_inner p ha hη).const_mul s), integral_const_mul]
  have hval : (∫ x, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a x) (ξ x)) (η x) ∂μ) =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((a + ξ) x)) (η x) ∂μ) - L := by
    simp only [PParabolic.Equation.Internal.Replacement.shiftedFlux, inner_sub_left]
    exact integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p (ha.add hξ) hη)
      (PParabolic.Equation.Internal.integrable_pFlux_inner p ha hη)
  rw [hval]
  convert! hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => heq s) using 1

end Wiener.Replacement

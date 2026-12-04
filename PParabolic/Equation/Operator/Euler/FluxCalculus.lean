/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.FluxPairing
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
namespace Wiener
end Wiener


/-! Convex norm-power calculus and monotonicity of the actual Euclidean p-flux. -/

public section

open Set
open scoped Topology

namespace Wiener

/-- Euclidean norm power is convex throughout the full finite range `p > 1`. -/
theorem _root_.PParabolic.Equation.Internal.convexOn_norm_p_rpow {n : ℕ} (p : PParabolic.Exponent) :
    ConvexOn ℝ univ (fun x : PParabolic.HilbertVec n => ‖x‖ ^ p.val) := by
  have hnorm : ConvexOn ℝ (univ : Set (PParabolic.HilbertVec n)) norm := convexOn_norm convex_univ
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  calc
    ‖a • x + b • y‖ ^ p.val ≤ (a * ‖x‖ + b * ‖y‖) ^ p.val :=
      Real.rpow_le_rpow (norm_nonneg _)
        (by simpa only [smul_eq_mul] using hnorm.2 hx hy ha hb hab) p.pos.le
    _ ≤ a • ‖x‖ ^ p.val + b • ‖y‖ ^ p.val := by
      simpa only [smul_eq_mul] using
        (convexOn_rpow p.one_lt.le).2 (norm_nonneg x) (norm_nonneg y) ha hb hab

/-- The derivative of the unnormalized norm power is the actual p-flux pairing. -/
theorem _root_.PParabolic.Equation.Internal.hasDerivAt_norm_p_rpow_line {n : ℕ} (p : PParabolic.Exponent)
    (x d : PParabolic.HilbertVec n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖x + s • d‖ ^ p.val)
      (p.val * inner ℝ (PParabolic.Equation.pFlux p (x + t • d)) d) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id t).smul_const d).const_add x
  simpa only [PParabolic.Equation.pFlux, inner_smul_left, smul_apply, innerSL_apply_apply,
    smul_eq_mul, mul_assoc] using!
    (hasFDerivAt_norm_rpow (x + t • d) p.one_lt).comp_hasDerivAt t hline

/-- Monotonicity follows by restricting the convex norm power to the line
joining the two points and comparing its derivatives at zero and one. -/
theorem _root_.PParabolic.Equation.Internal.pFlux_monotone {n : ℕ} (p : PParabolic.Exponent) (x y : PParabolic.HilbertVec n) :
    0 ≤ inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  let g : ℝ → ℝ := fun t => ‖y + t • (x - y)‖ ^ p.val
  have hconv : ConvexOn ℝ univ g := by
    have h := (PParabolic.Equation.Internal.convexOn_norm_p_rpow (n := n) p).comp_affineMap
      (AffineMap.lineMap y x)
    simpa only [preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module', add_comm, g] using h
  have hdiff (t : ℝ) : HasDerivAt g
      (p.val * inner ℝ (PParabolic.Equation.pFlux p (y + t • (x - y))) (x - y)) t := by
    exact PParabolic.Equation.Internal.hasDerivAt_norm_p_rpow_line p y (x - y) t
  have hm := hconv.monotoneOn_deriv (fun t _ => (hdiff t).differentiableAt)
  have hle := hm (mem_univ 0) (mem_univ 1) zero_le_one
  rw [(hdiff 0).deriv, (hdiff 1).deriv] at hle
  simp only [zero_smul, add_zero, one_smul, (show y + (x - y) = x by abel)] at hle
  rw [inner_sub_left]
  exact sub_nonneg.mpr ((mul_le_mul_iff_right₀ p.pos).mp hle)

end Wiener

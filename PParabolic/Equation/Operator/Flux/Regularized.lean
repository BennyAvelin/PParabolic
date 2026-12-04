/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.Equation
namespace Wiener
end Wiener


/-! The regularized singular flux of the resolutivity source. -/

@[expose] public section

namespace Wiener

/-- The regularized radial flux, with the unregularized value at zero parameter. -/
noncomputable def _root_.PParabolic.Equation.Internal.regularizedFlux {n : ℕ} (p : PParabolic.Exponent) (δ : NNReal)
    (x : PParabolic.HilbertVec n) : PParabolic.HilbertVec n :=
  if δ = 0 then PParabolic.Equation.pFlux p x
  else ((δ : ℝ) ^ 2 + ‖x‖ ^ 2) ^ ((p.val - 2) / 2) • x

@[simp] theorem _root_.PParabolic.Equation.Internal.regularizedFlux_zero_parameter {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.HilbertVec n) : PParabolic.Equation.Internal.regularizedFlux p 0 x = PParabolic.Equation.pFlux p x := by
  simp [PParabolic.Equation.Internal.regularizedFlux]

theorem _root_.PParabolic.Equation.Internal.regularizedFlux_of_pos {n : ℕ} (p : PParabolic.Exponent) {δ : NNReal} (hδ : 0 < δ)
    (x : PParabolic.HilbertVec n) : PParabolic.Equation.Internal.regularizedFlux p δ x =
      ((δ : ℝ) ^ 2 + ‖x‖ ^ 2) ^ ((p.val - 2) / 2) • x := by
  simp only [PParabolic.Equation.Internal.regularizedFlux, if_neg (ne_of_gt hδ)]

end Wiener

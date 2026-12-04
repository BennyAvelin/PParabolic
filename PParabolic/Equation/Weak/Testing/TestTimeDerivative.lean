/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Product rules for the weak time derivative of smooth scalar tests. -/

open scoped ContDiff

public section

namespace PParabolic.Equation.LocalEnergy.Weak

variable {n : ℕ}

/-- The weak time derivative obeys the pointwise product rule on smooth scalar tests. -/
theorem testTimeDerivative_mul
    (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (z : PParabolic.Space n × ℝ) :
    testTimeDerivative (φ * ψ) z =
      testTimeDerivative φ z * ψ z + φ z * testTimeDerivative ψ z := by
  have hφ' : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
  have hψ' : DifferentiableAt ℝ ψ z := (hψ.differentiable (by simp)).differentiableAt
  change fderiv ℝ (φ * ψ) z (0, 1) = _
  rw [fderiv_mul hφ' hψ']
  simp only [add_apply, smul_apply, smul_eq_mul]
  simp only [testTimeDerivative]
  ring

end PParabolic.Equation.LocalEnergy.Weak

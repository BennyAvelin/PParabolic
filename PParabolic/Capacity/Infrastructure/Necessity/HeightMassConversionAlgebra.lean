/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Tactic
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity

/-- Algebraic mass conversion following the two energy estimates. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.height_mass_conversion_algebra (p ell C E₁ Eell M₁ Mell : ℝ)
    (hp : 2 < p) (hell : 0 < ell) (hC : 0 ≤ C)
    (hE : Eell ≤ C * (ell ^ p + ell ^ (p / (p-1))) * E₁)
    (hE₁ : E₁ ≤ M₁) (hM : (ell/4) * Mell ≤ Eell) :
    Mell ≤ (4*C) * (ell ^ (p-1) + ell ^ (1/(p-1))) * M₁ := by
  have hfactor : 0 ≤ C * (ell ^ p + ell ^ (p / (p-1))) :=
    mul_nonneg hC (add_nonneg (Real.rpow_nonneg hell.le _) (Real.rpow_nonneg hell.le _))
  have hpow₁ : ell ^ p = ell * ell ^ (p-1) := by
    calc
      ell ^ p = ell ^ ((1 : ℝ) + (p-1)) := by congr 1 ; ring
      _ = ell ^ (1 : ℝ) * ell ^ (p-1) := Real.rpow_add hell _ _
      _ = _ := by rw [Real.rpow_one]
  have hpow₂ : ell ^ (p/(p-1)) = ell * ell ^ (1/(p-1)) := by
    have hpne : p-1 ≠ 0 := by linarith
    calc
      ell ^ (p/(p-1)) = ell ^ ((1 : ℝ) + 1/(p-1)) := by
        congr 1
        field_simp
        ; ring
      _ = ell ^ (1 : ℝ) * ell ^ (1/(p-1)) := Real.rpow_add hell _ _
      _ = _ := by rw [Real.rpow_one]
  have hbound := le_trans hM (le_trans hE (mul_le_mul_of_nonneg_left hE₁ hfactor))
  rw [hpow₁,hpow₂] at hbound
  nlinarith
end Wiener.Necessity

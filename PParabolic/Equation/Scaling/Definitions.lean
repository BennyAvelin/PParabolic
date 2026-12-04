/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Analysis.Calculus.FDeriv.Prod
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Literal intrinsic affine pullbacks of raw values, gradients, and tests. -/

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Scaling

/-- Value in intrinsic affine coordinates. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue {n : ℕ} (x0 : PParabolic.Space n) (t0 R T K : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  K⁻¹ * u (x0 + R • z.1, t0 + T * z.2)

/-- Physical Euclidean gradient in intrinsic affine coordinates. -/
@[expose] def _root_.PParabolic.Equation.LocalEnergy.Scaling.scaledGradient {n : ℕ} (x0 : PParabolic.Space n) (t0 R T K : ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (z : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (R / K) • g (x0 + R • z.1, t0 + T * z.2)

/-- A normalized test expressed in the original physical coordinates. -/
@[expose] def _root_.PParabolic.Equation.LocalEnergy.Scaling.pushedTest {n : ℕ} (x0 : PParabolic.Space n) (t0 R T : ℝ)
    (φ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  φ (R⁻¹ • (z.1 - x0), (z.2 - t0) / T)

/-- Positive scalar homogeneity of the literal Euclidean p-flux. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos {n : ℕ} (p : PParabolic.Exponent) {a : ℝ} (ha : 0 < a)
    (g : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (a • g) = a ^ (p.val - 1) • PParabolic.Equation.pFlux p g := by
  rw [PParabolic.Equation.pFlux, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    Real.mul_rpow ha.le (norm_nonneg g), smul_smul, PParabolic.Equation.pFlux, smul_smul]
  congr 1
  have hpow : a ^ (p.val - 2) * a = a ^ (p.val - 1) := by
    calc
      _ = a ^ (p.val - 2) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ ((p.val - 2) + 1) := (Real.rpow_add ha _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ = (a ^ (p.val - 2) * a) * ‖g‖ ^ (p.val - 2) := by ring
    _ = _ := by rw [hpow]

end Wiener.LocalEnergy.Scaling

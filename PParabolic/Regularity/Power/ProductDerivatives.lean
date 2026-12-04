/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Scalar
public import PParabolic.Equation.Weak.Basic.Definitions
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Literal partial derivatives of theta(t)*phi(x,t)^p for joint cutoffs. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Power

/-- The compact temporal multiplier contributes no spatial derivative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.testSpatialGradient_temporal_mul_power {n : ℕ} (p : PParabolic.Exponent)
    {phi : PParabolic.Space n × ℝ → ℝ} {theta : ℝ → ℝ} {y : PParabolic.Space n × ℝ}
    (hphi : DifferentiableAt ℝ phi y) (htheta : DifferentiableAt ℝ theta y.2) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => theta z.2 * phi z ^ p.val) y =
      (theta y.2 * (p.val * phi y ^ (p.val - 1))) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y := by
  have hp := hphi.hasFDerivAt.rpow_const (p := p.val) (Or.inr p.one_lt.le)
  have ht := htheta.hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have hd := ht.mul hp
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z => theta z.2 * phi z ^ p.val) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    (theta y.2 * (p.val * phi y ^ (p.val - 1))) * fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have he := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hd.fderiv
  change fderiv ℝ (fun z => theta z.2 * phi z ^ p.val) y (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    theta y.2 * (p.val * phi y ^ (p.val - 1) * fderiv ℝ phi y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) +
      phi y ^ p.val * (deriv theta y.2 * 0) at he
  simpa only [mul_zero, add_zero, mul_assoc] using he

/-- Both the theta derivative and the genuine joint cutoff time derivative
remain present. The formula includes phi=0 and noninteger p>1. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.testTimeDerivative_temporal_mul_power {n : ℕ} (p : PParabolic.Exponent)
    {phi : PParabolic.Space n × ℝ → ℝ} {theta : ℝ → ℝ} {y : PParabolic.Space n × ℝ}
    (hphi : DifferentiableAt ℝ phi y) (htheta : DifferentiableAt ℝ theta y.2) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => theta z.2 * phi z ^ p.val) y =
      deriv theta y.2 * phi y ^ p.val +
        theta y.2 * (p.val * phi y ^ (p.val - 1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y) := by
  have hp := hphi.hasFDerivAt.rpow_const (p := p.val) (Or.inr p.one_lt.le)
  have ht := htheta.hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have hd := ht.mul hp
  change fderiv ℝ (fun z => theta z.2 * phi z ^ p.val) y (0, 1) = _
  have he := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => L (0, 1)) hd.fderiv
  change fderiv ℝ (fun z => theta z.2 * phi z ^ p.val) y (0, 1) =
    theta y.2 * (p.val * phi y ^ (p.val - 1) * fderiv ℝ phi y (0, 1)) +
      phi y ^ p.val * (deriv theta y.2 * 1) at he
  rw [he]
  change theta y.2 * (p.val * phi y ^ (p.val - 1) * fderiv ℝ phi y (0, 1)) +
      phi y ^ p.val * (deriv theta y.2 * 1) = _
  dsimp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
  ring

end Wiener.LocalEnergy.Power

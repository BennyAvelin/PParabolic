/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions

/-! The space-time spatial divergence of a flux and the classical residual of a smooth profile. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PParabolic.Equation.Internal

/-- The joint ambient formula for the spatial divergence, used to establish
product-class membership. -/
def spaceTimeSpatialDivergence {n : ℕ}
    (F : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun w : Space n × ℝ => F w i) z
    (FunctionSpaces.Internal.basisVec i, 0)

end PParabolic.Equation.Internal

namespace PParabolic.Equation

/-- The classical parabolic residual of a smooth profile, with the time
derivative minus the spatial divergence of its p-flux. -/
def classicalResidual {n : ℕ} (p : PParabolic.Exponent)
    (v : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative v z -
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      (fun y => PParabolic.Equation.pFlux p
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient v y)) z

end PParabolic.Equation

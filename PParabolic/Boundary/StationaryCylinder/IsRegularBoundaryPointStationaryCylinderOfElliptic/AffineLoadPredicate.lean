/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
public import PParabolic.Equation.Operator.Euler.Equation

import PParabolic.Elliptic.Dirichlet.AffineLoad

@[expose] public section

noncomputable section

open MeasureTheory

namespace PParabolic.Internal.TierE

/-- The affine trace and constant physical p-flux load condition. -/
def te_e2a_load_pred {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) : Prop :=
  PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
    ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D,
        inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        f * ∫ x in D, φ.toW1pFunction.toFun x

end PParabolic.Internal.TierE

end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.OrderedAffineTruncationGradient

import PParabolic.Equation.Operator.SharpCoercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PParabolic.Elliptic.Comparison.AffineTruncation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff

namespace PParabolic.Internal.TierE

/-- Ordered affine boundary data and ordered flux pairings imply almost-everywhere
order of the corresponding Sobolev witnesses. -/
theorem te_e2a_comparison {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (g₁ g₂ : Space n → ℝ)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
    (hb₁ : Elliptic.Internal.Comparison.HasAffineTrace p D g₁ b₁)
    (hb₂ : Elliptic.Internal.Comparison.HasAffineTrace p D g₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (hflux : ∀ φ : FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ φ.toW1pFunction.toFun x) →
      (∫ x in D,
        inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₁.grad x)))
          (HilbertVec.ofVec (φ.toW1pFunction.grad x))) ≤
      (∫ x in D,
        inner ℝ (Equation.pFlux p (HilbertVec.ofVec (b₂.grad x)))
          (HilbertVec.ofVec (φ.toW1pFunction.grad x)))) :
    ∀ᵐ x ∂volume.restrict D, b₁.toFun x ≤ b₂.toFun x := PParabolic.Elliptic.Internal.Comparison.ae_le_of_ordered_affine_trace_of_flux_le hn p hp hD hDb g₁ g₂ hg₁ hg₂ b₁ b₂ hb₁ hb₂ horder hflux
end PParabolic.Internal.TierE

end

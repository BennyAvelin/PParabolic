/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.OrderedAffineTruncationValues
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
public import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalTruncation
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient

import Mathlib.Tactic.Ring
import PParabolic.Elliptic.Comparison.AffineTruncation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff

namespace PParabolic.Internal.TierE.OrderedAffineTruncationGradient

/-- The strict positive-excess set for ordered affine Sobolev data. -/
def excessSet {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q) (k : ℝ) : Set (Space n) :=
  {x | x ∈ D ∧ b₁.toFun x - b₂.toFun x > k}

/-- The vector field `1_{A_k}(∇b₁-∇b₂)` associated with `excessSet`. -/
noncomputable def excessGradient {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q) (k : ℝ) : Space n → Space n := by
  classical
  exact fun x => if x ∈ excessSet p b₁ b₂ k then b₁.grad x - b₂.grad x else 0

end PParabolic.Internal.TierE.OrderedAffineTruncationGradient

namespace PParabolic.Internal.TierE

/-- Choose one zero-trace representative of the ordered affine excess whose value
is `(b₁-b₂-k)₊` and whose weak gradient is the strict excess indicator times
`∇b₁-∇b₂`. On the threshold level set the representative gradient is zero. -/
theorem te_e2a_truncation_gradient {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g₁ g₂ : Space n → ℝ) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
    (hb₁ : Elliptic.Internal.Comparison.HasAffineTrace p D g₁ b₁)
    (hb₂ : Elliptic.Internal.Comparison.HasAffineTrace p D g₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ wₖ : FunctionSpaces.W10pFunction D p.q,
      wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) ∧
      wₖ.toW1pFunction.grad =ᵐ[volume.restrict D]
        OrderedAffineTruncationGradient.excessGradient p b₁ b₂ k := PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_zero_trace_with_gradient p hD hDb g₁ g₂ hg₁ hg₂ b₁ b₂ hb₁ hb₂ horder k hk
end PParabolic.Internal.TierE

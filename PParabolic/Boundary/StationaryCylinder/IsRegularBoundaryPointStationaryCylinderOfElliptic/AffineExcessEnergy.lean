/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Comparison.AffineLoadBounds

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadPredicate
public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.OrderedAffineTruncationGradient
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.EuclideanMidpointIntegral
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Equation.Operator.SharpCoercivity

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PParabolic.Internal.TierE

set_option linter.style.haveILetI false in
/-- The single ordered-truncation
witness satisfies the supported load energy estimate. -/
theorem te_e2a_level_energy {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g₁ g₂ : PParabolic.Space n → ℝ)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (f₁ f₂ : ℝ) (b₁ b₂ : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hb₁ : te_e2a_load_pred p D g₁ f₁ b₁)
    (hb₂ : te_e2a_load_pred p D g₂ f₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ wₖ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) ∧
      wₖ.toW1pFunction.grad =ᵐ[volume.restrict D]
        OrderedAffineTruncationGradient.excessGradient p b₁ b₂ k ∧
      (2 : ℝ) ^ (2 - p.val) *
          (∫ x in D,
          PParabolic.spatialLength (wₖ.toW1pFunction.grad x) ^ p.val) ≤
        max (f₁ - f₂) 0 *
          ∫ x in D, wₖ.toW1pFunction.toFun x := @PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_energy_le n _hn p hp D hD hDb g₁ g₂ hg₁ hg₂ f₁ f₂ b₁ b₂ hb₁ hb₂ horder k hk


end PParabolic.Internal.TierE

end

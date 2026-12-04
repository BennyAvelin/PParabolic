/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear

import Mathlib.Tactic.Ring
import PParabolic.Elliptic.Comparison.AffineTruncation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open PParabolic
open scoped ContDiff

namespace PParabolic.Internal.TierE

/-- Produce one zero-trace witness for the positive part of the difference of two
ordered affine-trace data, with a nonnegative constant shift. -/
theorem te_e2a_truncation_values {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g₁ g₂ : Space n → ℝ) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (b₁ b₂ : FunctionSpaces.W1pFunction D p.q)
    (hb₁ : Elliptic.Internal.Comparison.HasAffineTrace p D g₁ b₁)
    (hb₂ : Elliptic.Internal.Comparison.HasAffineTrace p D g₂ b₂)
    (horder : ∀ᵐ x ∂volume.restrict D, g₁ x ≤ g₂ x)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ wₖ : FunctionSpaces.W10pFunction D p.q,
      wₖ.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => max (b₁.toFun x - b₂.toFun x - k) 0) := PParabolic.Elliptic.Internal.Comparison.exists_affine_excess_zero_trace p hD hDb g₁ g₂ hg₁ hg₂ b₁ b₂ hb₁ hb₂ horder k hk
end PParabolic.Internal.TierE

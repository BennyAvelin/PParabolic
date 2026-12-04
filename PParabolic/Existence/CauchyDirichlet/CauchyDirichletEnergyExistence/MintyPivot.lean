/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The source graph pivot pairing for a difference of knots. -/
@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- The source adjoint evaluates the Hilbert difference against the new knot. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_pivot_difference {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (v w : PParabolic.MixedGraph p hD) :
    PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v - w)) v =
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v - PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
  have h := (PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb).2.2.2.2
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v - w)) v
  simpa only [map_sub] using h

end Wiener.Resolutivity.Dirichlet
end

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.BidualTransfer
public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.InnerProductSpace.Basic
namespace Wiener
end Wiener


public section

open MeasureTheory

namespace Wiener

/-- Surjectivity of canonical evaluation passes from a real normed space to its
dual. The representing dual element is the literal composition with evaluation. -/
theorem _root_.PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_strongDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X)) := by
  intro B
  let f : StrongDual ℝ X := B.comp (NormedSpace.inclusionInDoubleDual ℝ X)
  refine ⟨f, ?_⟩
  ext L
  obtain ⟨x, hx⟩ := hX L
  change L f = B L
  rw [← hx]
  rfl

end Wiener

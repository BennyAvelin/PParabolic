/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.WholeSpace.Exhaustion

/-! The complementary pieces for the finite upper estimate. -/

public section

open Set

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

set_option linter.unusedVariables false in
/-- The complementary piece in `s:finite-complement` is cut out by the closed past strip. -/
theorem _root_.PParabolic.Coefficient.Internal.finiteComplementPiece_eq
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hzero : 0 ∈ frontier Θ) (R : ℝ)
    (hR : 0 < R) (j : {j : ℕ // 0 < j}) :
    finiteComplementPiece Θ R j =
      Θᶜ ∩ (closure (euclideanBall R) ×ˢ Icc (-4 * intrinsicTime j.val) (-2 * intrinsicTime j.val)) :=
  rfl

set_option linter.unusedVariables false in
/-- The finite complementary tail is the union of the pieces from `N` through `m`. -/
theorem _root_.PParabolic.Coefficient.Internal.finiteComplementTail_eq
    (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (hzero : 0 ∈ frontier Θ) (R : ℝ)
    (hR : 0 < R) (N m : ℕ) (hN : 0 < N) (hNm : N ≤ m) :
    finiteComplementTail Θ R N m =
      ⋃ j : {j : ℕ // 0 < j ∧ N ≤ j ∧ j ≤ m}, finiteComplementPiece Θ R ⟨j.val, j.property.1⟩ :=
  rfl

end PParabolic.Coefficient.Internal

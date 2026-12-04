/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
namespace Wiener.Resolutivity

theorem _root_.PParabolic.Existence.Internal.Resolutivity.local_difference_coercivity {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a gk gl : PParabolic.HilbertVec n) :
    0 < (2 : ℝ) ^ (2 - p.val) / (p.val - 1) ∧
    ((2 : ℝ) ^ (2 - p.val) / (p.val - 1)) * ‖gk - gl‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p (a + gk) - PParabolic.Equation.pFlux p (a + gl)) (gk - gl) := by
  obtain ⟨hc, h⟩ := PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp.le
  refine ⟨hc, ?_⟩
  simpa only [add_sub_add_left_eq_sub] using h n (a + gk) (a + gl)
end Wiener.Resolutivity

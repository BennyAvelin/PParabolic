/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IterationGeometryShift
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
namespace Wiener.Necessity

theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsic_radius_ratio_bounds (a : ℤ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hr : ∀ k, (2:ℝ)^(-1/(2*(2-p)))*b k ≤ b (k+1) ∧
      b (k+1) ≤ ((2:ℝ)^(-1/(2*(2-p))))⁻¹*b k) :
    (∀ k : ℕ, (2:ℝ)^(-3/(2*p)) ≤
      PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (a+(k+1)) / PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k) ∧
      PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (a+(k+1)) / PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k) ≤
        (2:ℝ)^(-1/(2*p))) ∧ (2:ℝ)^(-1/(2*p)) < 1 := by
  have h := PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry_shift a p hp hp2 b hb hr
  exact ⟨h.2.1, h.2.2.1⟩
end Wiener.Necessity

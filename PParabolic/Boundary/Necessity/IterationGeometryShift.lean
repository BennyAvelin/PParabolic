/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.IterationGeometry
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Wiener Set Filter
open scoped Topology ENNReal BigOperators NNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry_shift (a : ℤ) (p : ℝ) (hp : 0 < p) (hp2 : p < 2)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hr : ∀ k, (2:ℝ)^(-1/(2*(2-p)))*b k ≤ b (k+1) ∧
      b (k+1) ≤ ((2:ℝ)^(-1/(2*(2-p))))⁻¹*b k) :
    (∀ k : ℕ,
      (PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (a+(k+1)) /
        PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k))^p =
          (1/2:ℝ)*(b (k+1)/b k)^(p-2)) ∧
    (∀ k : ℕ, (2:ℝ)^(-3/(2*p)) ≤
      PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (a+(k+1)) /
        PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k) ∧
      PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (a+(k+1)) /
        PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k) ≤ (2:ℝ)^(-1/(2*p))) ∧
    (2:ℝ)^(-1/(2*p)) < 1 ∧
    Tendsto (fun k : ℕ => PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k)) atTop (𝓝 0) ∧
    (∀ j : ℤ, -2 * PParabolic.Capacity.Necessity.dyadicTime (j-1) = -4 * PParabolic.Capacity.Necessity.dyadicTime j ∧
      (-2 * PParabolic.Capacity.Necessity.dyadicTime j) - (-2 * PParabolic.Capacity.Necessity.dyadicTime (j-1)) = 2 * PParabolic.Capacity.Necessity.dyadicTime j ∧
      2 * PParabolic.Capacity.Necessity.dyadicTime j = PParabolic.Capacity.Necessity.dyadicTime (j-1)) := by
  obtain ⟨he,hbnd,hlt,hlim,htime⟩ := PParabolic.Boundary.Internal.Necessity.intrinsic_iteration_geometry p hp hp2 b hb hr
  let c : ℝ := PParabolic.Capacity.Necessity.dyadicTime a ^ (1/p)
  have hc : 0 < c := Real.rpow_pos_of_pos (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos a) _
  have hscale (k : ℕ) : PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k) =
      c*PParabolic.Capacity.Necessity.intrinsicRadius p (b k) k := by
    have ht : PParabolic.Capacity.Necessity.dyadicTime (a+k) =
        PParabolic.Capacity.Necessity.dyadicTime a*PParabolic.Capacity.Necessity.dyadicTime k := by
      unfold PParabolic.Capacity.Necessity.dyadicTime
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      push_cast
      ring
    unfold PParabolic.Capacity.Necessity.intrinsicRadius
    rw [ht, show (b k)^(p-2)*(PParabolic.Capacity.Necessity.dyadicTime a*PParabolic.Capacity.Necessity.dyadicTime k) =
      PParabolic.Capacity.Necessity.dyadicTime a*((b k)^(p-2)*PParabolic.Capacity.Necessity.dyadicTime k) by ring,
      Real.mul_rpow (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos a).le
        (mul_nonneg (Real.rpow_nonneg (hb k).le _) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos k).le)]
  have hratio (k : ℕ) : PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (a+(k+1)) /
      PParabolic.Capacity.Necessity.intrinsicRadius p (b k) (a+k) =
      PParabolic.Capacity.Necessity.intrinsicRadius p (b (k+1)) (k+1) /
        PParabolic.Capacity.Necessity.intrinsicRadius p (b k) k := by
    have hs := hscale (k+1)
    simp only [Nat.cast_add,Nat.cast_one] at hs
    rw [hs,hscale k]
    exact mul_div_mul_left _ _ hc.ne'
  refine ⟨fun k => ?_,fun k => ?_,hlt,?_,htime⟩
  · rw [hratio k]
    exact he k
  · rw [hratio k]
    exact hbnd k
  · simpa only [hscale,mul_zero] using hlim.const_mul c


end Wiener.Necessity

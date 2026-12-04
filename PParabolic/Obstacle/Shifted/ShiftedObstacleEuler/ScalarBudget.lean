/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The graph-norm estimate obtained from a nonnegative energy budget. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_rpow_of_root_bound (p W x : ℝ) (hp : 0 < p) (hW : 0 ≤ W)
    (hx : 0 ≤ x) (h : x ≤ W ^ (1 / p)) : x ^ p ≤ W := by
  calc
    x ^ p ≤ (W ^ (1 / p)) ^ p := Real.rpow_le_rpow hx h hp.le
    _ = W := by
      rw [one_div, Real.rpow_inv_rpow hW hp.ne']

/-- A common bound from the scalar source estimates, fixed before discretization. -/
private theorem c6_combine_scalar_budgets (p E W B D F K S x y b d f tau : ℝ)
    (hp : 0 < p) (hE : 0 ≤ E) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (htau : 0 ≤ tau)
    (hks : K + S ≤ E) (hs : S ≤ E)
    (hbar : x ≤ W ^ (1 / p)) (hhat : y ≤ W ^ (1 / p))
    (hb : b ≤ B) (hd : d ≤ D) (hf : f ≤ F) :
    let C := E + 2 * W + B + D + F
    0 ≤ C ∧ K + S + x ^ p + y ^ p ≤ C ∧ b + d + f ≤ C ∧
      (tau / 3) * S ≤ C * tau := by
  have hxW := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_rpow_of_root_bound p W x hp hW hx hbar
  have hyW := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c6_rpow_of_root_bound p W y hp hW hy hhat
  have hC : 0 ≤ E + 2 * W + B + D + F := by positivity
  refine ⟨hC, ?_, ?_, ?_⟩
  · linarith only [hks, hxW, hyW, hB, hD, hF]
  · linarith only [hb, hd, hf, hE, hW]
  · have ht : (tau / 3) * S ≤ (tau / 3) * E :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have he : 0 ≤ tau * E := mul_nonneg htau hE
    have hc : 0 ≤ tau * (2 * W + B + D + F) := by positivity
    nlinarith only [ht, he, hc]
/-- A constant determined by the energy and dual integral bounds. -/
private theorem c6_combine_integral_budgets (p q E W B D F K S x y b d f tau : ℝ)
    (hp : 0 < p) (_hq : 0 < q) (hE : 0 ≤ E) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (htau : 0 ≤ tau)
    (hks : K + S ≤ E) (hs : S ≤ E)
    (hbar : x ≤ W ^ (1 / p)) (hhat : y ≤ W ^ (1 / p))
    (hb : b ≤ B ^ (1 / q)) (hd : d ≤ D ^ (1 / q)) (hf : f ≤ F ^ (1 / q)) :
    let C := E + 2 * W + B ^ (1 / q) + D ^ (1 / q) + F ^ (1 / q)
    0 ≤ C ∧ K + S + x ^ p + y ^ p ≤ C ∧ b + d + f ≤ C ∧
      (tau / 3) * S ≤ C * tau := by
  have hBr : 0 ≤ B ^ (1 / q) := Real.rpow_nonneg hB _
  have hDr : 0 ≤ D ^ (1 / q) := Real.rpow_nonneg hD _
  have hFr : 0 ≤ F ^ (1 / q) := Real.rpow_nonneg hF _
  exact c6_combine_scalar_budgets p E W (B ^ (1 / q)) (D ^ (1 / q))
    (F ^ (1 / q)) K S x y b d f tau hp hE hW hBr hDr hFr hx hy htau hks hs
    hbar hhat hb hd hf

end Wiener.Resolutivity.Obstacle
end

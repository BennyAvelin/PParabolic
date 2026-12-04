/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ForcedWaitingGroupedSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity


public section
namespace Wiener.Necessity

/-- Algebraic absorption in one grouped waiting step. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.grouped_waiting_absorption
    (C₀ K C q a B : ℝ)
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hshrink : C₀ * q ≤ 1 / 4) (hlarge : 2 * C₀ * C ≤ K)
    (hB : B ≤ (K * q + C) * a) :
    C₀ * B ≤ K * a := by
  have hcoef : C₀ * (K * q + C) ≤ K := by
    have hq := mul_le_mul_of_nonneg_left hshrink hK
    nlinarith only [hq, hlarge, hK]
  calc
    C₀ * B ≤ C₀ * ((K * q + C) * a) := mul_le_mul_of_nonneg_left hB hC₀
    _ = (C₀ * (K * q + C)) * a := by ring
    _ ≤ K * a := mul_le_mul_of_nonneg_right hcoef ha

/-- Finite group induction once the growth theorem supplies each endpoint step. -/
private theorem grouped_waiting_scalar_induction
    (C₀ K C q : ℝ) (A F a : ℕ → ℝ)
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (ha : ∀ k, 0 ≤ a k) (hshrink : C₀ * q ≤ 1 / 4)
    (hlarge : 2 * C₀ * C ≤ K) (hbase : A 0 ≤ K * a 0)
    (hratio : ∀ k, a k ≤ q * a (k+1))
    (hsource : ∀ k, F k ≤ C * a (k+1))
    (hstep : ∀ k, A (k+1) ≤ C₀ * (A k + F k)) :
    ∀ k, A k ≤ K * a k := by
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    have hprev : A k ≤ K * (q * a (k+1)) :=
      ih.trans (mul_le_mul_of_nonneg_left (hratio k) hK)
    have hsum : A k + F k ≤ (K * q + C) * a (k+1) := by
      nlinarith only [hprev, hsource k]
    exact (hstep k).trans (PParabolic.Boundary.Internal.Necessity.grouped_waiting_absorption C₀ K C q (a (k+1))
      (A k + F k) hC₀ hK (ha (k+1)) hshrink hlarge hsum)

end Wiener.Necessity

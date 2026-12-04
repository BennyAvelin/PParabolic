/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicScale
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
/-- Exact low-level band powers, before summing the actual bands. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_band_low_powers (p E D M k : ℝ) (hp : 2 < p)
    (hE : 0 < E) (hD : 0 < D) (hM : 0 < M) (hk : 0 < k) :
    (E*(2*k)*M)^((p-1)/p)*(D*M/k)^(1/p) =
      (2*E)^((p-1)/p)*M*D^(1/p)*k^((p-2)/p) := by
  have hp0 : p ≠ 0 := (lt_trans (by norm_num : (0:ℝ)<2) hp).ne'
  rw [show E*(2*k)*M = (2*E)*M*k by ring,
    Real.mul_rpow (mul_pos (mul_pos (by norm_num) hE) hM).le hk.le,
    Real.mul_rpow (mul_pos (by norm_num) hE).le hM.le,
    Real.div_rpow (mul_pos hD hM).le hk.le,
    Real.mul_rpow hD.le hM.le]
  calc
    _ = (2*E)^((p-1)/p)*D^(1/p)*
        (M^((p-1)/p)*M^(1/p))*(k^((p-1)/p)/k^(1/p)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hM,← Real.rpow_sub hk,
        show (p-1)/p+1/p=1 by field_simp; ring,
        show (p-1)/p-1/p=(p-2)/p by ring,Real.rpow_one]
      ring
/-- Exact high-level band powers, with the ALL-p source exponent. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_band_high_powers (n p E H M k : ℝ) (hn : 0 < n) (hp : 2 < p)
    (hE : 0 < E) (hH : 0 < H) (hM : 0 < M) (hk : 0 < k) :
    (E*(2*k)*M)^((p-1)/p)*(H*M^(1+p/n)*k^(-(p-1+p/n)))^(1/p) =
      (2*E)^((p-1)/p)*H^(1/p)*M^(1+1/n)*k^(-1/n) := by
  have hp0 : p ≠ 0 := (lt_trans (by norm_num : (0:ℝ)<2) hp).ne'
  have hn0 : n ≠ 0 := hn.ne'
  rw [show E*(2*k)*M = (2*E)*M*k by ring,
    Real.mul_rpow (mul_pos (mul_pos (by norm_num) hE) hM).le hk.le,
    Real.mul_rpow (mul_pos (by norm_num) hE).le hM.le,
    Real.mul_rpow (mul_pos hH (Real.rpow_pos_of_pos hM _)).le (Real.rpow_pos_of_pos hk _).le,
    Real.mul_rpow hH.le (Real.rpow_pos_of_pos hM _).le,
    ← Real.rpow_mul hM.le,← Real.rpow_mul hk.le]
  calc
    _ = (2*E)^((p-1)/p)*H^(1/p)*
        (M^((p-1)/p)*M^((1+p/n)*(1/p)))*
        (k^((p-1)/p)*k^(-(p-1+p/n)*(1/p))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hM,← Real.rpow_add hk,
        show (p-1)/p+(1+p/n)*(1/p)=1+1/n by field_simp; ring,
        show (p-1)/p+(-(p-1+p/n))*(1/p) = -1/n by field_simp; ring]
end Wiener.Necessity

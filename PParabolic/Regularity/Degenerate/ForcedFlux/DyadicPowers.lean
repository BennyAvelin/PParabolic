/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicCover
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
/-- Exact positive and negative dyadic-height powers. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.forced_dyadic_height_powers (k0 a : ℝ) (hk0 : 0 < k0) (j : ℕ) :
    (k0*(2:ℝ)^(j:ℤ))^(-a) = k0^(-a)*((2:ℝ)^(-a))^j ∧
    (k0*(2:ℝ)^(-((j:ℤ)+1)))^a = k0^a*((2:ℝ)^(-a))^(j+1) := by
  have htwo : (0:ℝ) ≤ 2 := by norm_num
  have hpow (i : ℤ) (b : ℝ) : (k0*(2:ℝ)^i)^b = k0^b*(2:ℝ)^((i:ℝ)*b) := by
    rw [Real.mul_rpow hk0.le (zpow_nonneg htwo _),← Real.rpow_intCast,
      ← Real.rpow_mul htwo]
  constructor
  · rw [hpow,show ((j:ℤ):ℝ)*(-a)=(-a)*(j:ℝ) by push_cast; ring,
      Real.rpow_mul_natCast htwo]
  · rw [hpow,show ((-((j:ℤ)+1):ℤ):ℝ)*a=(-a)*((j+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_mul_natCast htwo]
end Wiener.Necessity

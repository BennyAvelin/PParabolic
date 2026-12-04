/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Product
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Combining spatial and time derivative bounds at the parabolic power. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Moser

/-- A gap at most one absorbs both the constant and the first time derivative
into the spatial power. The input inequalities are generic scalar arithmetic. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoff_power_gap_bound {p K g X Y : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hg : 0 < g) (hg1 : g ≤ 1) (hX0 : 0 ≤ X)
    (hX : X ≤ 8 * K / g) (hY : Y ≤ 4 * K / g) :
    1 + X ^ p + Y ≤ (1 + (8 * K) ^ p + 4 * K) / g ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hginv : 1 ≤ g⁻¹ := (one_le_inv₀ hg).mpr hg1
  have hpow : g⁻¹ ≤ (g⁻¹) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hginv hp
  have h1 : 1 ≤ (g⁻¹) ^ p := Real.one_le_rpow hginv hp0
  have hx : X ^ p ≤ (8 * K) ^ p * (g⁻¹) ^ p := by
    convert Real.rpow_le_rpow hX0 hX hp0 using 1
    rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg (by norm_num) hK) (inv_nonneg.mpr hg.le)]
  have hy : Y ≤ (4 * K) * (g⁻¹) ^ p :=
    hY.trans (by simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hK))
  have hsum := add_le_add (add_le_add h1 hx) hy
  calc
    _ ≤ (1 + (8 * K) ^ p + 4 * K) * (g⁻¹) ^ p := by
      linarith only [hsum]
    _ = (1 + (8 * K) ^ p + 4 * K) / g ^ p := by
      rw [Real.inv_rpow hg.le, div_eq_mul_inv]

end Wiener.LocalEnergy.Moser

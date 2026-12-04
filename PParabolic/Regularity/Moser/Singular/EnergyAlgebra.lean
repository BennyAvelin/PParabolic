/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Singular.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Singular
end Wiener.LocalEnergy.Moser.Singular


/-! Uniform scalar coefficient bookkeeping for the singular energy summary. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Moser.Singular

/-- All transformed-energy coefficients fit the source's harmless m^(p+2).
The coefficient C is the already proved uniform Caccioppoli constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.energy_coefficient_bounds (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    {m C : ℝ} (hm : 2 ≤ m) (hC : 0 ≤ C) :
    C*m ≤ (3*C+2)*m^(p.val+2) ∧
      (2 : ℝ)^(p.val-1)*(PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m^p.val*C*m+1) ≤
        (3*C+2)*m^(p.val+2) := by
  have hm1 : 1 ≤ m := one_le_two.trans hm
  have hm0 : 0 < m := zero_lt_two.trans_le hm
  have hmp0 : 0 ≤ m^p.val := Real.rpow_nonneg hm0.le _
  have hg0 := PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_pos p.pos hm
  have hgp : PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m ^ p.val ≤ m ^ p.val :=
    Real.rpow_le_rpow hg0.le (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma_le p.one_lt hm) p.pos.le
  have htwo : (2 : ℝ)^(p.val-1) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hp] : p.val-1 ≤ 1)
  have hpow1 : m ≤ m^(p.val+2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith only [p.pos] : 1 ≤ p.val+2)
  have hpow0 : 1 ≤ m^(p.val+2) := Real.one_le_rpow hm1 (by linarith only [p.pos])
  have hmprod : m^p.val*m ≤ m^(p.val+2) := by
    calc
      _ = m^(p.val+1) := by rw [Real.rpow_add hm0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hcm := mul_le_mul_of_nonneg_left hpow1 hC
  have hgpC := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgp hC) hm0.le
  have hcmprod : m^p.val*C*m ≤ C*m^(p.val+2) := by
    calc
      _ = C*(m^p.val*m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmprod hC
  have hterm0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.gamma p.val m^p.val*C*m+1 := by positivity
  have hscale := mul_le_mul_of_nonneg_right htwo hterm0
  have hbig0 : 0 ≤ C*m^(p.val+2) := mul_nonneg hC (Real.rpow_nonneg hm0.le _)
  constructor
  · nlinarith only [hcm, hpow0, hbig0]
  · nlinarith only [hscale, hgpC, hcmprod, hpow0, hbig0]

end Wiener.LocalEnergy.Moser.Singular

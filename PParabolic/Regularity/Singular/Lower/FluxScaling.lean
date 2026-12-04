/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Lower.Algebra
import Mathlib.Tactic.FieldSimp
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower

/-! Exact space-time powers in the singular annular flux estimate.
-/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular.Lower

private theorem scaled_height_rpow (p R Te h d a : ℝ)
    (hR : 0 < R) (hTe : 0 ≤ Te) (hh : 0 ≤ h) :
    (h * (Te / R ^ p) ^ d) ^ a =
      h ^ a * Te ^ (d*a) * R ^ (-(p*(d*a))) := by
  rw [Real.mul_rpow hh (Real.rpow_nonneg (div_nonneg hTe (Real.rpow_nonneg hR.le p)) d)]
  rw [← Real.rpow_mul (div_nonneg hTe (Real.rpow_nonneg hR.le p))]
  rw [Real.div_rpow hTe (Real.rpow_nonneg hR.le p)]
  rw [← Real.rpow_mul hR.le]
  rw [Real.rpow_neg hR.le]
  ring

private theorem flux_power_identities (p : ℝ) (hp : 1 < p) (hp2 : p < 2) :
    (1/p + (1/(2-p))*(2*(p-1)/p) = 1/(2-p)) ∧
    (-1 - p*((1/(2-p))*(2*(p-1)/p)) = -p*(1/(2-p))) ∧
    (1 + (1/(2-p))*(p-1) = 1/(2-p)) ∧
    (-1 - (p-1) - p*((1/(2-p))*(p-1)) = -p*(1/(2-p))) := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have h2p : 2-p ≠ 0 := sub_ne_zero.mpr hp2.ne'
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring


/-- Both physical flux terms have exactly the same singular space-time scale. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_flux_terms (n : ℕ) (p R Te h : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hR : 0 < R) (hTe : 0 < Te) (hh : 0 ≤ h) :
    R ^ ((n : ℝ)-1) *
      (Te ^ (1/p) * (h*(Te/R^p)^(1/(2-p))) ^ (2*(p-1)/p) +
        Te * R ^ (-(p-1)) * (h*(Te/R^p)^(1/(2-p))) ^ (p-1)) =
    Te ^ (1/(2-p)) * R ^ ((n : ℝ)-p*(1/(2-p))) *
      (h ^ (2*(p-1)/p) + h ^ (p-1)) := by
  obtain ⟨hτ1, hR1, hτ2, hR2⟩ := Wiener.LocalEnergy.Singular.Lower.flux_power_identities p hp hp2
  rw [Wiener.LocalEnergy.Singular.Lower.scaled_height_rpow p R Te h (1/(2-p)) (2*(p-1)/p) hR hTe.le hh,
    Wiener.LocalEnergy.Singular.Lower.scaled_height_rpow p R Te h (1/(2-p)) (p-1) hR hTe.le hh]
  have ht1 : Te ^ (1/p) * Te ^ ((1/(2-p))*(2*(p-1)/p)) = Te ^ (1/(2-p)) := by
    rw [← Real.rpow_add hTe,hτ1]
  have hr1 : R ^ ((n : ℝ)-1) * R ^ (-(p*((1/(2-p))*(2*(p-1)/p)))) =
      R ^ ((n : ℝ)-p*(1/(2-p))) := by
    rw [← Real.rpow_add hR]
    congr 1
    linarith only [hR1]
  have ht2 : Te * Te ^ ((1/(2-p))*(p-1)) = Te ^ (1/(2-p)) := by
    conv_lhs => lhs; rw [← Real.rpow_one Te]
    rw [← Real.rpow_add hTe,hτ2]
  have hr2 : R ^ ((n : ℝ)-1) * R ^ (-(p-1)) * R ^ (-(p*((1/(2-p))*(p-1)))) =
      R ^ ((n : ℝ)-p*(1/(2-p))) := by
    rw [← Real.rpow_add hR,← Real.rpow_add hR]
    congr 1
    linarith only [hR2]
  calc
    _ = (Te ^ (1/p) * Te ^ ((1/(2-p))*(2*(p-1)/p))) *
          (R ^ ((n : ℝ)-1) * R ^ (-(p*((1/(2-p))*(2*(p-1)/p))))) * h ^ (2*(p-1)/p) +
        (Te * Te ^ ((1/(2-p))*(p-1))) *
          (R ^ ((n : ℝ)-1) * R ^ (-(p-1)) * R ^ (-(p*((1/(2-p))*(p-1))))) * h ^ (p-1) := by ring
    _ = _ := by rw [ht1,hr1,ht2,hr2]; ring

/-- The extinction upper scale removes the mass and radius from the flux prefactor. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.extinction_scale_power_bound (n : ℕ) (p C R m Te : ℝ)
    (hp : p < 2) (hC : 0 < C) (hR : 0 < R) (hm : 0 < m) (hTe : 0 ≤ Te)
    (hscale : Te ≤ C * R ^ (p - (n : ℝ)*(2-p)) * m ^ (2-p)) :
    Te ^ (1/(2-p)) * R ^ ((n : ℝ)-p*(1/(2-p))) ≤ C ^ (1/(2-p)) * m := by
  have hd : 0 < 1/(2-p) := one_div_pos.mpr (sub_pos.mpr hp)
  have h2p : 2-p ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hmexp : (2-p)*(1/(2-p)) = 1 := by field_simp [h2p]
  have hRexp : (p-(n:ℝ)*(2-p))*(1/(2-p)) + ((n:ℝ)-p*(1/(2-p))) = 0 := by
    field_simp [h2p]
    ring
  have hpow := Real.rpow_le_rpow hTe hscale hd.le
  apply le_trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hR.le _))
  rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg hm.le _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le,← Real.rpow_mul hm.le,hmexp,Real.rpow_one]
  apply le_of_eq
  calc
    _ = (C ^ (1/(2-p))*m) *
      (R ^ ((p-(n:ℝ)*(2-p))*(1/(2-p))) * R ^ ((n:ℝ)-p*(1/(2-p)))) := by ring
    _ = C ^ (1/(2-p))*m := by rw [← Real.rpow_add hR,hRexp,Real.rpow_zero,mul_one]

/-- The source normalized height gives exactly the annular time-order height. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.height_normalization_identity (p R t Te b : ℝ) (hR : 0 < R)
    (ht : 0 < t) (hTe : 0 ≤ Te) :
    (Te/t)^(1/(2-p))*b =
      (b*(R^p/t)^(1/(2-p)))*(Te/R^p)^(1/(2-p)) := by
  have hRp : 0 < R^p := Real.rpow_pos_of_pos hR _
  rw [mul_assoc,← Real.mul_rpow (div_nonneg hRp.le ht.le) (div_nonneg hTe hRp.le)]
  have he : (R^p/t)*(Te/R^p) = Te/t := by field_simp
  rw [he,mul_comm]

/-- The two radius-time factors cancel, without any exponent sign restriction. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.radius_time_rpow_cancel (p R t : ℝ) (hR : 0 < R) (ht : 0 < t) :
    (R^p/t)^(1/(2-p))*(t/R^p)^(1/(2-p)) = 1 := by
  have hRp : 0 < R^p := Real.rpow_pos_of_pos hR _
  rw [← Real.mul_rpow (div_nonneg hRp.le ht.le) (div_nonneg ht.le hRp.le)]
  have he : (R^p/t)*(t/R^p) = 1 := by field_simp
  rw [he,Real.one_rpow]
end Wiener.LocalEnergy.Singular.Lower

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Scale
public import PParabolic.Regularity.Moser.Singular.Exponents
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Intrinsic restart height and extinction-delay identities. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_smoothing_factor (n : ℕ) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    {R m : ℝ} (hR : 0 < R) (hm : 0 < m) :
    (R^(p.val-(n:ℝ)*(2-p.val))*m^(2-p.val))^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
      m^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) = m/R^(n:ℝ) := by
  have hle : PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val = p.val-(n:ℝ)*(2-p.val) := by
    dsimp [PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda]
    ring
  have hlam : p.val-(n:ℝ)*(2-p.val) ≠ 0 := by
    rw [← hle]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow).ne'
  have heR : (p.val-(n:ℝ)*(2-p.val))*(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) = -(n:ℝ) := by
    rw [hle]
    exact mul_div_cancel₀ _ hlam
  have hem : (2-p.val)*(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
      p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val = 1 := by
    rw [hle,← mul_div_assoc,← add_div]
    apply (div_eq_iff hlam).mpr
    ring
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul hR.le,← Real.rpow_mul hm.le,heR,mul_assoc,
    ← Real.rpow_add hm,hem,Real.rpow_one,Real.rpow_neg hR.le,div_eq_mul_inv,mul_comm]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_radius_factor (n : ℕ) (p : PParabolic.Exponent) (hpHigh : p.val < 2)
    {R m : ℝ} (hR : 0 < R) (hm : 0 < m) :
    ((R^(p.val-(n:ℝ)*(2-p.val))*m^(2-p.val))/R^p.val)^(1/(2-p.val)) = m/R^(n:ℝ) := by
  have h2 : 2-p.val ≠ 0 := (sub_pos.mpr hpHigh).ne'
  have heR : (p.val-(n:ℝ)*(2-p.val))*(1/(2-p.val))-p.val*(1/(2-p.val)) = -(n:ℝ) := by
    field_simp
    ring
  have hem : (2-p.val)*(1/(2-p.val)) = 1 := mul_one_div_cancel h2
  rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hm.le _))
      (Real.rpow_nonneg hR.le _),
    Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul hR.le,← Real.rpow_mul hm.le,← Real.rpow_mul hR.le,hem,Real.rpow_one]
  calc
    _ = m*(R^((p.val-(n:ℝ)*(2-p.val))*(1/(2-p.val)))/R^(p.val*(1/(2-p.val)))) := by ring
    _ = _ := by rw [← Real.rpow_sub hR,heR,Real.rpow_neg hR.le,div_eq_mul_inv]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_extinction_delay (n : ℕ) (p : PParabolic.Exponent)
    {R m H : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 ≤ H) :
    R^p.val*(H*m/R^(n:ℝ))^(2-p.val) =
      H^(2-p.val)*(R^(p.val-(n:ℝ)*(2-p.val))*m^(2-p.val)) := by
  rw [Real.div_rpow (mul_nonneg hH hm.le) (Real.rpow_nonneg hR.le _),
    Real.mul_rpow hH hm.le,← Real.rpow_mul hR.le]
  calc
    _ = H^(2-p.val)*(R^p.val/R^((n:ℝ)*(2-p.val)))*m^(2-p.val) := by ring
    _ = _ := by rw [← Real.rpow_sub hR]; ring

end Wiener.LocalEnergy.Singular

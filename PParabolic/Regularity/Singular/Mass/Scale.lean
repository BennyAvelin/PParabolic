/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Exact intrinsic mass and radius cancellation for the singular flux estimate. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular

/-- The time exponent after the annular energy and Holder steps. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_time_exponent_identity (p : PParabolic.Exponent) (hp : p.val < 2) :
    1 + (1/(2-p.val))*(p.val-1) = 1/(2-p.val) := by
  have hne : 2-p.val ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [hne]
  ring

/-- The intrinsic lambda exponent cancels the physical radius power exactly. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_radius_exponent_identity (n : ℕ) (p : PParabolic.Exponent) (hp : p.val < 2) :
    (p.val-(n:ℝ)*(2-p.val))/(2-p.val) + (n:ℝ)-p.val/(2-p.val) = 0 := by
  have hne : 2-p.val ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [hne]
  ring

/-- At the intrinsic time, the flux scale is a structural power times mass.
The statement keeps every radius and mass factor; no constant absorbs data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_intrinsic_scale_identity (n : ℕ) (p : PParabolic.Exponent) (hp : p.val < 2)
    {R m c : ℝ} (hR : 0 < R) (hm : 0 < m) (hc : 0 ≤ c) :
    (c * R^(p.val-(n:ℝ)*(2-p.val)) * m^(2-p.val))^(1/(2-p.val)) *
        R^((n:ℝ)-p.val/(2-p.val)) = c^(1/(2-p.val))*m := by
  let δ : ℝ := 1/(2-p.val)
  let lam : ℝ := p.val-(n:ℝ)*(2-p.val)
  have hne : 2-p.val ≠ 0 := (sub_pos.mpr hp).ne'
  have hmexp : (2-p.val)*δ = 1 := by dsimp only [δ]; exact mul_one_div_cancel hne
  have hRexp : lam*δ + ((n:ℝ)-p.val/(2-p.val)) = 0 := by
    dsimp only [lam,δ]
    rw [mul_one_div]
    linarith only [PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_radius_exponent_identity n p hp]
  change (c*R^lam*m^(2-p.val))^δ * R^((n:ℝ)-p.val/(2-p.val)) = c^δ*m
  rw [Real.mul_rpow (mul_nonneg hc (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg hm.le _),
    Real.mul_rpow hc (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le,← Real.rpow_mul hm.le,hmexp,Real.rpow_one]
  calc
    _ = c^δ*m*(R^(lam*δ)*R^((n:ℝ)-p.val/(2-p.val))) := by ring
    _ = c^δ*m*R^(lam*δ+((n:ℝ)-p.val/(2-p.val))) := by rw [Real.rpow_add hR]
    _ = _ := by rw [hRexp,Real.rpow_zero,mul_one]

/-- Choosing a structural time coefficient controls the source mass-loss
scale throughout the CLOSED persistence interval. This is a scalar calculus
helper; the PDE mass-loss estimate must still be proved from original data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_loss_scale_le_half (n : ℕ) (p : PParabolic.Exponent) (hp : p.val < 2)
    {K R m t : ℝ} (hK : 0 < K) (hR : 0 < R) (hm : 0 < m)
    (ht : 0 ≤ t)
    (hsmall : t ≤ (1/(2*K))^(2-p.val) *
      R^(p.val-(n:ℝ)*(2-p.val)) * m^(2-p.val)) :
    K*t^(1/(2-p.val))*R^((n:ℝ)-p.val/(2-p.val)) ≤ m/2 := by
  have hδ : 0 < 1/(2-p.val) := one_div_pos.mpr (sub_pos.mpr hp)
  have hc : 0 < (1/(2*K))^(2-p.val) :=
    Real.rpow_pos_of_pos (one_div_pos.mpr (mul_pos (by norm_num) hK)) _
  have hscale := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_intrinsic_scale_identity n p hp hR hm hc.le
  have hcoef : ((1/(2*K))^(2-p.val))^(1/(2-p.val)) = 1/(2*K) := by
    simpa only [one_div] using Real.rpow_rpow_inv
      (x := 1/(2*K)) (y := 2-p.val)
      (one_div_nonneg.mpr (mul_nonneg (by norm_num) hK.le)) (sub_pos.mpr hp).ne'
  rw [hcoef] at hscale
  calc
    _ ≤ K*((1/(2*K))^(2-p.val) * R^(p.val-(n:ℝ)*(2-p.val)) *
        m^(2-p.val))^(1/(2-p.val))*R^((n:ℝ)-p.val/(2-p.val)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht hsmall hδ.le) hK.le)
        (Real.rpow_nonneg hR.le _)
    _ = K*((1/(2*K))*m) := by rw [mul_assoc,hscale]
    _ = m/2 := by field_simp [hK.ne']

end Wiener.LocalEnergy.Singular

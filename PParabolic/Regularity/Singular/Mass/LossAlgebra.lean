/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Scale
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Exact powers in the physical annular energy and mass-loss calculation. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_height_factor (p : PParabolic.Exponent) {R t C : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    C*(t/(R/2)^p.val)^(1/(2-p.val)) =
      (C*((2:ℝ)^p.val)^(1/(2-p.val)))*t^(1/(2-p.val))*
        R^(-p.val*(1/(2-p.val))) := by
  rw [Real.div_rpow hR.le (by norm_num : (0:ℝ) ≤ 2),div_div_eq_mul_div,
    Real.div_rpow (mul_nonneg ht (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _))
      (Real.rpow_nonneg hR.le _),
    Real.mul_rpow ht (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _),← Real.rpow_mul hR.le]
  rw [div_eq_mul_inv,← Real.rpow_neg hR.le]
  ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_energy_factor (n : ℕ) (p : PParabolic.Exponent)
    {R t H K Cp V : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    Cp*(H*t^(1/(2-p.val))*R^(-p.val*(1/(2-p.val))))^p.val *
      (K/R)^p.val * (V*R^(n:ℝ)*t) =
    (Cp*H^p.val*K^p.val*V)*
      t^(p.val*(1/(2-p.val))+1)*
      R^(-p.val*p.val*(1/(2-p.val))-p.val+(n:ℝ)) := by
  simp (disch := positivity) only [Real.mul_rpow,Real.div_rpow,← Real.rpow_mul]
  rw [div_eq_mul_inv (K^p.val) (R^p.val),← Real.rpow_neg hR.le]
  calc
    _ = (Cp*H^p.val*K^p.val*V)*
        (t^((1/(2-p.val))*p.val)*t^(1:ℝ))*
        (R^((-p.val*(1/(2-p.val)))*p.val)*R^(-p.val)*R^(n:ℝ)) := by
          rw [Real.rpow_one]; ring
    _ = _ := by
      rw [← Real.rpow_add ht,← Real.rpow_add hR,
        ← Real.rpow_add hR]
      congr 2 <;> ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_flux_factor (n : ℕ) (p : PParabolic.Exponent) (hpHigh : p.val < 2)
    {R t E K V : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hE : 0 ≤ E) (hV : 0 ≤ V) :
    K/R * (E*t^(p.val*(1/(2-p.val))+1)*
      R^(-p.val*p.val*(1/(2-p.val))-p.val+(n:ℝ)))^((p.val-1)/p.val) *
      (V*R^(n:ℝ)*t)^(1/p.val) =
    (K*E^((p.val-1)/p.val)*V^(1/p.val))*t^(1/(2-p.val))*
      R^((n:ℝ)-p.val/(2-p.val)) := by
  have hpne : p.val ≠ 0 := p.pos.ne'
  have h2ne : 2-p.val ≠ 0 := (sub_pos.mpr hpHigh).ne'
  have htexp : (p.val*(1/(2-p.val))+1)*((p.val-1)/p.val)+1/p.val =
      1/(2-p.val) := by field_simp; ring
  have hRexp : -1+(-p.val*p.val*(1/(2-p.val))-p.val+(n:ℝ))*((p.val-1)/p.val)+
      (n:ℝ)*(1/p.val) = (n:ℝ)-p.val/(2-p.val) := by
    field_simp; ring
  simp (disch := positivity) only [Real.mul_rpow,← Real.rpow_mul]
  rw [div_eq_mul_inv K R,← Real.rpow_neg_one]
  calc
    _ = (K*E^((p.val-1)/p.val)*V^(1/p.val))*
        (t^((p.val*(1/(2-p.val))+1)*((p.val-1)/p.val))*t^(1/p.val))*
        (R^(-1:ℝ)*R^((-p.val*p.val*(1/(2-p.val))-p.val+(n:ℝ))*((p.val-1)/p.val))*
          R^((n:ℝ)*(1/p.val))) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht,← Real.rpow_add hR,← Real.rpow_add hR,htexp,hRexp]

end Wiener.LocalEnergy.Singular

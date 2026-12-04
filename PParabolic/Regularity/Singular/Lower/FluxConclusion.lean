/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Lower.FluxScaling
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! The complete scalar conclusion of the singular flux argument.
The PDE flux estimate and extinction scale are explicit conditional helper inputs;
this file does not claim the original-data energy lower theorem. -/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular.Lower

/-- Structural positive lower height from the two actual annular flux terms.
Constants precede all radii, masses, times and slice heights. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_lower_constant_of_flux_bound (n : ℕ) (p K C : ℝ)
    (hp : 1 < p) (hp2 : p < 2) (hK : 0 < K) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R m t Te b : ℝ),
      0 < R → 0 < m → 0 < t → 0 < Te → 0 ≤ b →
      Te ≤ C * R ^ (p-(n:ℝ)*(2-p)) * m ^ (2-p) →
      m/2 ≤ K * (R ^ ((n:ℝ)-1) *
        (Te ^ (1/p) * (((Te/t)^(1/(2-p)))*b) ^ (2*(p-1)/p) +
          Te * R ^ (-(p-1)) * (((Te/t)^(1/(2-p)))*b) ^ (p-1))) →
      c * (t/R^p)^(1/(2-p)) ≤ b := by
  let K' := K * C^(1/(2-p))
  have hK' : 0 < K' := mul_pos hK (Real.rpow_pos_of_pos hC _)
  obtain ⟨c, hc, hscalar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_scalar_lower_constant p K' hp hp2 hK'
  refine ⟨c,hc,?_⟩
  intro R m t Te b hR hm ht hTe hb hscale hflux
  let h := b*(R^p/t)^(1/(2-p))
  have hh : 0 ≤ h := mul_nonneg hb
    (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) ht.le) _)
  have hsum : 0 ≤ h^(2*(p-1)/p) + h^(p-1) :=
    add_nonneg (Real.rpow_nonneg hh _) (Real.rpow_nonneg hh _)
  have hident : (Te/t)^(1/(2-p))*b = h*(Te/R^p)^(1/(2-p)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.height_normalization_identity p R t Te b hR ht hTe.le
  rw [hident,PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.normalized_flux_terms n p R Te h hp hp2 hR hTe hh] at hflux
  have hscale' := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.extinction_scale_power_bound n p C R m Te hp2 hC hR hm hTe.le hscale
  have hbound : m/2 ≤ K' * (h^(2*(p-1)/p)+h^(p-1)) * m := by
    calc
      _ ≤ K * (Te^(1/(2-p))*R^((n:ℝ)-p*(1/(2-p))) *
          (h^(2*(p-1)/p)+h^(p-1))) := hflux
      _ ≤ K * ((C^(1/(2-p))*m) * (h^(2*(p-1)/p)+h^(p-1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale' hsum) hK.le
      _ = _ := by dsimp only [K']; ring
  have hhalf : (1/2 : ℝ) ≤ K' * (h^(2*(p-1)/p)+h^(p-1)) := by
    have he : m/2 = (1/2 : ℝ)*m := by ring
    rw [he] at hbound
    exact (mul_le_mul_iff_left₀ hm).mp hbound
  have hsmall : c ≤ h := hscalar h hh hhalf
  have hfactor : 0 ≤ (t/R^p)^(1/(2-p)) :=
    Real.rpow_nonneg (div_nonneg ht.le (Real.rpow_nonneg hR.le _)) _
  have hcancel : h * (t/R^p)^(1/(2-p)) = b := by
    dsimp only [h]
    rw [mul_assoc,PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.radius_time_rpow_cancel p R t hR ht,mul_one]
  exact (mul_le_mul_of_nonneg_right hsmall hfactor).trans_eq hcancel

end Wiener.LocalEnergy.Singular.Lower

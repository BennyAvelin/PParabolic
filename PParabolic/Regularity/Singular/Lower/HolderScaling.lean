/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Lower.FluxScaling
public import Mathlib.Analysis.MeanInequalitiesPow
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower

/-! Exact physical powers in the energy-to-flux Holder step.
-/

public section
noncomputable section
namespace Wiener.LocalEnergy.Singular.Lower

private theorem holder_flux_term_identities (n : ℕ) (p R S Te : ℝ)
    (hp : 1 < p) (hR : 0 < R) (hS : 0 ≤ S) (hTe : 0 < Te) :
    (R⁻¹*(S^(2:ℝ)*R^(n:ℝ))^((p-1)/p)*(Te*R^(n:ℝ))^(1/p) =
      R^((n:ℝ)-1)*Te^(1/p)*S^(2*((p-1)/p))) ∧
    (R⁻¹*(Te*S^p*R^((n:ℝ)-p))^((p-1)/p)*(Te*R^(n:ℝ))^(1/p) =
      R^((n:ℝ)-1)*Te*R^(-(p-1))*S^(p-1)) := by
  let q := (p-1)/p
  let r := 1/p
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hqr : q+r = 1 := by dsimp only [q,r]; field_simp; ring
  have hpq : p*q = p-1 := by dsimp only [q]; field_simp
  have hR1 : -1+(n:ℝ)*q+(n:ℝ)*r = (n:ℝ)-1 := by nlinarith only [hqr]
  have hR2 : -1+((n:ℝ)-p)*q+(n:ℝ)*r = ((n:ℝ)-1)+(-(p-1)) := by
    nlinarith only [hqr,hpq]
  have htime : (Te*R^(n:ℝ))^r = Te^r*R^((n:ℝ)*r) := by
    rw [Real.mul_rpow hTe.le (Real.rpow_nonneg hR.le _),← Real.rpow_mul hR.le]
  constructor
  · change R⁻¹*(S^(2:ℝ)*R^(n:ℝ))^q*(Te*R^(n:ℝ))^r = _
    rw [Real.mul_rpow (Real.rpow_nonneg hS _) (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hS,← Real.rpow_mul hR.le,htime]
    calc
      _ = (R^(-1:ℝ)*R^((n:ℝ)*q)*R^((n:ℝ)*r))*Te^r*S^(2*q) := by
        rw [Real.rpow_neg_one]; ring
      _ = R^((-1+(n:ℝ)*q)+(n:ℝ)*r)*Te^r*S^(2*q) := by
        rw [Real.rpow_add hR,Real.rpow_add hR]
      _ = _ := by rw [hR1]
  · change R⁻¹*(Te*S^p*R^((n:ℝ)-p))^q*(Te*R^(n:ℝ))^r = _
    rw [Real.mul_rpow (mul_nonneg hTe.le (Real.rpow_nonneg hS _))
        (Real.rpow_nonneg hR.le _),
      Real.mul_rpow hTe.le (Real.rpow_nonneg hS _),
      ← Real.rpow_mul hS,← Real.rpow_mul hR.le,htime,hpq]
    calc
      _ = (R^(-1:ℝ)*R^(((n:ℝ)-p)*q)*R^((n:ℝ)*r))*(Te^q*Te^r)*S^(p-1) := by
        rw [Real.rpow_neg_one]; ring
      _ = R^((-1+((n:ℝ)-p)*q)+(n:ℝ)*r)*Te^(q+r)*S^(p-1) := by
        rw [Real.rpow_add hR,Real.rpow_add hR,Real.rpow_add hTe]
      _ = _ := by rw [hR2,hqr,Real.rpow_one,Real.rpow_add hR]; ring


/-- The annular energy estimate and Holder produce exactly the two physical
flux terms used by the lower argument. No scale is absorbed into the constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.annular_holder_energy_bound (n : ℕ) (p R S Te K C E : ℝ)
    (hp : 1 < p) (hR : 0 < R) (hS : 0 ≤ S) (hTe : 0 < Te)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (henergy : E ≤ C*(S^(2:ℝ)*R^(n:ℝ)+Te*S^p*R^((n:ℝ)-p))) :
    (K/R)*E^((p-1)/p)*(Te*R^(n:ℝ))^(1/p) ≤
      (K*C^((p-1)/p))*R^((n:ℝ)-1)*
        (Te^(1/p)*S^(2*((p-1)/p))+Te*R^(-(p-1))*S^(p-1)) := by
  let q := (p-1)/p
  let r := 1/p
  let A := S^(2:ℝ)*R^(n:ℝ)
  let B := Te*S^p*R^((n:ℝ)-p)
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hp.le) hp0.le
  have hq1 : q ≤ 1 := (div_le_one hp0).mpr (sub_le_self _ zero_le_one)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hS _) (Real.rpow_nonneg hR.le _)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hTe.le (Real.rpow_nonneg hS _))
    (Real.rpow_nonneg hR.le _)
  have hpow : E^q ≤ C^q*(A^q+B^q) := by
    calc
      _ ≤ (C*(A+B))^q := Real.rpow_le_rpow hE henergy hq
      _ = C^q*(A+B)^q := Real.mul_rpow hC (add_nonneg hA hB)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow hA hB hq hq1)
        (Real.rpow_nonneg hC _)
  obtain ⟨hfirst,hsecond⟩ := Wiener.LocalEnergy.Singular.Lower.holder_flux_term_identities n p R S Te hp hR hS hTe
  change (K/R)*E^q*(Te*R^(n:ℝ))^r ≤ _
  calc
    _ ≤ (K/R)*(C^q*(A^q+B^q))*(Te*R^(n:ℝ))^r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (div_nonneg hK hR.le))
        (Real.rpow_nonneg (mul_nonneg hTe.le (Real.rpow_nonneg hR.le _)) _)
    _ = (K*C^q)*(R⁻¹*A^q*(Te*R^(n:ℝ))^r + R⁻¹*B^q*(Te*R^(n:ℝ))^r) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by
      dsimp only [A,B,q,r]
      rw [hfirst,hsecond]
      ring
end Wiener.LocalEnergy.Singular.Lower

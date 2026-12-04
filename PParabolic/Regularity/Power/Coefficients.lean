/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! The source epsilon factor dominates all constants after Young absorption. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Power

/-- Uniform bounds for the exact source factor. All dependence on epsilon is
displayed; these estimates have no state, domain, height or cutoff parameter. -/
private theorem power_coefficient_bounds {p eps : ℝ} (hp : 2 ≤ p) (heps : 0 < eps) :
    0 < (1 + eps) ^ p / (min 1 eps) ^ p ∧
    1 ≤ (1 + eps) ^ p / (min 1 eps) ^ p ∧
    (1 + eps) * eps ^ (1 - p) ≤ (1 + eps) ^ p / (min 1 eps) ^ p ∧
    eps ^ (-p) ≤ (1 + eps) ^ p / (min 1 eps) ^ p ∧
    (eps * (1 + eps))⁻¹ ≤ (1 + eps) ^ p / (min 1 eps) ^ p := by
  let m : ℝ := min 1 eps
  have hm : 0 < m := lt_min zero_lt_one heps
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmeps : m ≤ eps := min_le_right _ _
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have he1 : 1 ≤ 1 + eps := le_add_of_nonneg_right heps.le
  have hep : 0 < 1 + eps := lt_of_lt_of_le zero_lt_one he1
  have hmp : 0 < m ^ p := Real.rpow_pos_of_pos hm _
  have hnum : 1 ≤ (1 + eps) ^ p := Real.one_le_rpow he1 hp0
  have hden : m ^ p ≤ 1 := Real.rpow_le_one hm.le hm1 hp0
  have hfactor : 1 ≤ (1 + eps) ^ p / m ^ p :=
    (le_div_iff₀ hmp).mpr (by simpa only [one_mul] using hden.trans hnum)
  have hinv : 1 / m ^ p ≤ (1 + eps) ^ p / m ^ p :=
    div_le_div_of_nonneg_right hnum hmp.le
  refine ⟨div_pos (Real.rpow_pos_of_pos hep _) hmp, hfactor, ?_, ?_, ?_⟩
  · have hneg : 1 - p ≤ 0 := sub_nonpos.mpr hp1
    have hscale := Real.rpow_le_rpow_of_nonpos hm hmeps hneg
    have hnum2 : (1 + eps) * m ≤ (1 + eps) ^ p := by
      calc
        _ ≤ (1 + eps) * 1 := mul_le_mul_of_nonneg_left hm1 hep.le
        _ = 1 + eps := mul_one _
        _ ≤ (1 + eps) ^ p := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le he1 hp1
    calc
      _ ≤ (1 + eps) * m ^ (1 - p) := mul_le_mul_of_nonneg_left hscale hep.le
      _ = ((1 + eps) * m) / m ^ p := by rw [Real.rpow_sub hm, Real.rpow_one]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hnum2 hmp.le
  · have hscale := Real.rpow_le_rpow_of_nonpos hm hmeps (neg_nonpos.mpr hp0)
    calc
      _ ≤ m ^ (-p) := hscale
      _ = 1 / m ^ p := by rw [Real.rpow_neg hm.le, one_div]
      _ ≤ _ := hinv
  · have hmpm : m ^ p ≤ m := Real.rpow_le_self_of_le_one hm.le hm1 hp1
    have hprod : m ^ p ≤ eps * (1 + eps) :=
      hmpm.trans (hmeps.trans (le_mul_of_one_le_right heps.le he1))
    calc
      _ = 1 / (eps * (1 + eps)) := (one_div _).symm
      _ ≤ 1 / m ^ p := one_div_le_one_div_of_le hmp hprod
      _ ≤ _ := hinv

/-- Conversion from the two scalar energy estimates produced after absorption
to the exact source coefficient. This lemma is algebra, not a PDE hypothesis. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.absorbed_energy_add_le {p eps C E G P Q : ℝ}
    (hp : 2 ≤ p) (heps : 0 < eps) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hE : E ≤ (1 + eps) * C * eps ^ (1 - p) * P + p * Q)
    (hG : G ≤ 2 * C * eps ^ (-p) * P +
      2 * p * (eps * (1 + eps))⁻¹ * Q) :
    E + G ≤ (3 * C + 3 * p) *
      ((1 + eps) ^ p / (min 1 eps) ^ p) * (P + Q) := by
  let F := (1 + eps) ^ p / (min 1 eps) ^ p
  obtain ⟨hF0, hF1, hscale, hinv, htime⟩ := Wiener.LocalEnergy.Power.power_coefficient_bounds hp heps
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hEP : (1 + eps) * C * eps ^ (1 - p) * P ≤ C * F * P := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC) hP
    calc
      _ = C * ((1 + eps) * eps ^ (1 - p)) * P := by ring
      _ ≤ C * F * P := h
  have hEQ : p * Q ≤ p * F * Q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF1 hp0) hQ
  have hGP : 2 * C * eps ^ (-p) * P ≤ 2 * C * F * P := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num) hC)) hP
  have hGQ : 2 * p * (eps * (1 + eps))⁻¹ * Q ≤ 2 * p * F * Q := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htime (mul_nonneg (by norm_num) hp0)) hQ
  have hCQ : 0 ≤ 3 * C * F * Q :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hF0.le) hQ
  have hpP : 0 ≤ 3 * p * F * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) hF0.le) hP
  dsimp only [F] at hCQ hpP ⊢
  linarith only [hE, hG, hEP, hEQ, hGP, hGQ, hCQ, hpP]

end Wiener.LocalEnergy.Power

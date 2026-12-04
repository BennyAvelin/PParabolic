/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
open scoped Real

namespace Wiener.LocalEnergy.Degenerate

private theorem cold_reverse_holder_scalar_defect_bound
    (p b t : ℝ) (hp : 1 < p) (hb : 1 < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b^p * t^(p*(b-1)) * (1-t)^(p-1) ≤ b := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p-1 := by linarith
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  rcases eq_or_lt_of_le ht0 with hzero | htpos
  · subst t
    have hexp : 0 < p*(b-1) := mul_pos hp0 (sub_pos.mpr hb)
    rw [Real.zero_rpow (ne_of_gt hexp)]
    simp
    exact le_of_lt hb0
  · by_cases htone : t = 1
    · subst t
      rw [sub_self, Real.zero_rpow (ne_of_gt hp1)]
      simp
      exact le_of_lt hb0
    · have htlt : t < 1 := lt_of_le_of_ne ht1 htone
      let u : ℝ := (1-t)/t
      have hu : 0 ≤ u := by
        dsimp [u]
        exact div_nonneg (by linarith) htpos.le
      have huMul : u*t = 1-t := by
        dsimp [u]
        field_simp [htpos.ne']
      have hsumMul : (1+u)*t = 1 := by
        calc
          (1+u)*t = t + u*t := by ring
          _ = t + (1-t) := by rw [huMul]
          _ = 1 := by ring
      have hBernoulli := one_add_mul_self_le_rpow_one_add
        (le_trans (by norm_num : (-1 : ℝ) ≤ 0) hu) hb.le
      have hbu : b*u ≤ (1+u)^b := by linarith
      have hunit : (1+u)^b * t^b = 1 := by
        rw [← Real.mul_rpow (by positivity : 0 ≤ 1+u) htpos.le, hsumMul]
        simp
      have htpow : t^b = t^(b-1)*t := by
        calc
          t^b = t^((b-1)+1) := by congr 1; ring
          _ = t^(b-1)*t^1 := Real.rpow_add htpos (b-1) 1
          _ = t^(b-1)*t := by rw [Real.rpow_one]
      have hproduct : (b*u)*t^b ≤ (1+u)^b*t^b :=
        mul_le_mul_of_nonneg_right hbu (Real.rpow_nonneg htpos.le b)
      have htan : b*t^(b-1)*(1-t) ≤ 1 := by
        calc
          b*t^(b-1)*(1-t) = b*t^(b-1)*(u*t) := by rw [← huMul]
          _ = b*u*(t^(b-1)*t) := by ring
          _ = (b*u)*t^b := by rw [← htpow]
          _ ≤ (1+u)^b*t^b := hproduct
          _ = 1 := hunit
      have htpow_le : t^(b-1) ≤ 1 :=
        (Real.rpow_le_one_iff_of_pos htpos).2
          (Or.inr ⟨ht1, sub_nonneg.mpr hb.le⟩)
      let x : ℝ := b*t^(b-1)*(1-t)
      have hxpos : 0 < x := by
        dsimp [x]
        exact mul_pos (mul_pos hb0 (Real.rpow_pos_of_pos htpos _)) (by linarith)
      have hxle : x ≤ 1 := by simpa only [x] using htan
      have hxpow_le : x^(p-1) ≤ 1 :=
        (Real.rpow_le_one_iff_of_pos hxpos).2 (Or.inr ⟨hxle, hp1.le⟩)
      have htpow_mul : (t^(b-1))^(p-1) = t^((b-1)*(p-1)) :=
        (Real.rpow_mul htpos.le (b-1) (p-1)).symm
      have hxpow_expand : x^(p-1) =
          b^(p-1) * t^((b-1)*(p-1)) * (1-t)^(p-1) := by
        calc
          x^(p-1) = ((b*t^(b-1))*(1-t))^(p-1) := by rfl
          _ = (b*t^(b-1))^(p-1) * (1-t)^(p-1) :=
            Real.mul_rpow (by positivity) (by linarith)
          _ = (b^(p-1) * (t^(b-1))^(p-1)) * (1-t)^(p-1) := by
            rw [Real.mul_rpow hb0.le (Real.rpow_nonneg htpos.le _)]
          _ = b^(p-1) * t^((b-1)*(p-1)) * (1-t)^(p-1) := by
            rw [htpow_mul]
      have hbpow : b^p = b^(p-1)*b := by
        calc
          b^p = b^((p-1)+1) := by congr 1; ring
          _ = b^(p-1)*b^1 := Real.rpow_add hb0 (p-1) 1
          _ = b^(p-1)*b := by rw [Real.rpow_one]
      have htpow_expand : t^(p*(b-1)) =
          t^((b-1)*(p-1))*t^(b-1) := by
        calc
          t^(p*(b-1)) = t^(((b-1)*(p-1))+(b-1)) := by congr 1; ring
          _ = t^((b-1)*(p-1))*t^(b-1) :=
            Real.rpow_add htpos ((b-1)*(p-1)) (b-1)
      have hfactor : b^p * t^(p*(b-1)) * (1-t)^(p-1) =
          x^(p-1) * (b*t^(b-1)) := by
        rw [hbpow, htpow_expand, hxpow_expand]
        ring
      calc
        b^p * t^(p*(b-1)) * (1-t)^(p-1) = x^(p-1) * (b*t^(b-1)) := hfactor
        _ ≤ 1 * (b*t^(b-1)) :=
          mul_le_mul_of_nonneg_right hxpow_le (by positivity)
        _ ≤ b*1 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_left htpow_le hb0.le
        _ = b := by ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_cutoff_defect_derivative_bound
    (p b phi grad C L : ℝ) (hp : 1 < p) (hb : 1 < b)
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hgrad : grad^p ≤ C*L^p*(1-phi)^(p-1)) :
    b^p * phi^(p*(b-1)) * grad^p ≤ C*b*L^p := by
  have hscalar := Wiener.LocalEnergy.Degenerate.cold_reverse_holder_scalar_defect_bound p b phi hp hb hphi0 hphi1
  calc
    b^p * phi^(p*(b-1)) * grad^p ≤
        b^p * phi^(p*(b-1)) * (C*L^p*(1-phi)^(p-1)) :=
      mul_le_mul_of_nonneg_left hgrad (by positivity)
    _ = C*L^p*(b^p*phi^(p*(b-1))*(1-phi)^(p-1)) := by ring
    _ ≤ C*L^p*b :=
      mul_le_mul_of_nonneg_left hscalar (mul_nonneg hC (Real.rpow_nonneg hL p))
    _ = C*b*L^p := by ring

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_source_b_bound (p epsilon : ℝ)
    (hp : 2 < p) (he0 : -1 < epsilon) (he1 : epsilon < 0) :
    1 < (p-1+epsilon)/(1+epsilon) ∧
      (p-1+epsilon)/(1+epsilon) ≤ (p-1)/(1+epsilon) := by
  have hden : 0 < 1+epsilon := by linarith
  constructor
  · rw [lt_div_iff₀ hden]
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hden.le

end Wiener.LocalEnergy.Degenerate

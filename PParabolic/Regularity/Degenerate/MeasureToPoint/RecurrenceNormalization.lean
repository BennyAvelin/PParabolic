/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Wiener
end Wiener

/-! Scalar normalization of the source Holder estimate. -/
public section
open scoped Topology
namespace Wiener

/-- Pure scalar normalization. Every parameter in the resulting coefficient
precedes the physical radius and the two measure sequences. -/
theorem _root_.PParabolic.Regularity.Internal.normalized_lower_set_recurrence
    (d ε v η K b γ M a : ℝ)
    (hε : 0 < ε) (hv : 0 < v) (hη : 0 < η) (hK : 0 < K)
    (hb : 1 < b) (hM : 0 < M) (ha : a < 1)
    (r : ℝ) (hr : 0 < r) (A V : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (hV : ∀ j, η*(v*r^d) ≤ V j ∧ V j ≤ v*r^d)
    (hhold : ∀ j, ((1-a)*M/(2:ℝ)^(j+1))*A (j+1) ≤
      K*(b^γ)^j*r^(-d*ε)*(A j)^(1+ε)) :
    ∀ j, A (j+1)/V (j+1) ≤
      (2*K*v^ε/((1-a)*M*η)+1) * (2*b^γ)^j * (A j/V j)^(1+ε) := by
  let T := v*r^d
  have hT : 0 < T := mul_pos hv (Real.rpow_pos_of_pos hr _)
  have hδ : 0 < (1-a)*M := mul_pos (sub_pos.mpr ha) hM
  have hVpos (j : ℕ) : 0 < V j := (mul_pos hη hT).trans_le (hV j).1
  have hYpos (j : ℕ) : 0 ≤ A j/V j := div_nonneg (hA j) (hVpos j).le
  have hAY (j : ℕ) : A j ≤ (A j/V j)*T := by
    calc
      A j = (A j/V j)*V j := (div_mul_cancel₀ _ (hVpos j).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV j).2 (hYpos j)
  have hTc : r^(-d*ε)*T^ε = v^ε := by
    dsimp only [T]
    rw [Real.mul_rpow hv.le (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le]
    calc
      _ = v^ε*(r^(-d*ε)*r^(d*ε)) := by ring
      _ = _ := by rw [← Real.rpow_add hr]; simp only [neg_mul,neg_add_cancel,Real.rpow_zero,mul_one]
  have hnorm (y : ℝ) (hy : 0 ≤ y) (j : ℕ) :
      (K*(b^γ)^j*r^(-d*ε)*(y*T)^(1+ε))/(η*T) =
        (K*v^ε/η)*(b^γ)^j*y^(1+ε) := by
    rw [Real.mul_rpow hy hT.le,Real.rpow_add hT,Real.rpow_one]
    calc
      _ = (K*(b^γ)^j*y^(1+ε)/η)*(r^(-d*ε)*T^ε) := by
        field_simp [hη.ne',hT.ne']
      _ = _ := by rw [hTc]; ring
  intro j
  have hAj : A (j+1) ≤
      (K*(b^γ)^j*r^(-d*ε)*(A j)^(1+ε))/((1-a)*M/(2:ℝ)^(j+1)) := by
    apply (le_div_iff₀ (div_pos hδ (pow_pos (by norm_num) _))).2
    simpa only [mul_comm] using hhold j
  have hAj' : A (j+1) ≤
      (K*(b^γ)^j*r^(-d*ε)*((A j/V j)*T)^(1+ε))/((1-a)*M/(2:ℝ)^(j+1)) := by
    apply hAj.trans
    apply div_le_div_of_nonneg_right _ (div_nonneg hδ.le (by positivity))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hA j) (hAY j) (by positivity)) (by positivity)
  have hbound : A (j+1)/V (j+1) ≤
      (2*K*v^ε/((1-a)*M*η))*(2*b^γ)^j*(A j/V j)^(1+ε) := by
    calc
      _ ≤ A (j+1)/(η*T) :=
        div_le_div_of_nonneg_left (hA (j+1)) (mul_pos hη hT) (hV (j+1)).1
      _ ≤ ((K*(b^γ)^j*r^(-d*ε)*((A j/V j)*T)^(1+ε))/
          ((1-a)*M/(2:ℝ)^(j+1)))/(η*T) :=
        div_le_div_of_nonneg_right hAj' (mul_pos hη hT).le
      _ = ((K*(b^γ)^j*r^(-d*ε)*((A j/V j)*T)^(1+ε))/(η*T))/
          ((1-a)*M/(2:ℝ)^(j+1)) := by ring
      _ = ((K*v^ε/η)*(b^γ)^j*(A j/V j)^(1+ε))/
          ((1-a)*M/(2:ℝ)^(j+1)) := by rw [hnorm _ (hYpos j) j]
      _ = _ := by
        rw [pow_succ,mul_pow]
        field_simp [hη.ne',hδ.ne',pow_ne_zero j (by norm_num : (2:ℝ) ≠ 0)]
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) (Real.rpow_nonneg (hYpos j) _))

end Wiener

/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.ShiftedEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Quantitative monotonicity for p > 2 with a constant fixed before dimension,
 shift and vectors. This is the shift-independent coercivity estimate. -/

public section

open MeasureTheory
open scoped Topology

namespace Wiener.Replacement

/-- A dimension-independent uniform monotonicity constant. -/
@[expose] noncomputable def _root_.PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant (p : PParabolic.Exponent) : ℝ :=
  1 / (2 * (2 : ℝ) ^ (p.val - 2))

theorem _root_.PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos (p : PParabolic.Exponent) :
    0 < PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p := by
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))

private theorem pFlux_weighted_monotonicity {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (x y : PParabolic.HilbertVec n) :
    (‖x‖ ^ (p.val - 2) + ‖y‖ ^ (p.val - 2)) * ‖x - y‖ ^ 2 ≤
      2 * inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  have horder : 0 ≤ (‖x‖ ^ (p.val - 2) - ‖y‖ ^ (p.val - 2)) *
      (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) h (by linarith only [hp])))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) h (by linarith only [hp])))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
  rw [norm_sub_sq_real]
  simp only [PParabolic.Equation.pFlux, inner_sub_left, inner_sub_right, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm y x, starRingEnd_apply, star_trivial]
  nlinarith only [horder]

private theorem difference_weight_bound {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (x y : PParabolic.HilbertVec n) :
    ‖x - y‖ ^ (p.val - 2) ≤ (2 : ℝ) ^ (p.val - 2) *
      (‖x‖ ^ (p.val - 2) + ‖y‖ ^ (p.val - 2)) := by
  have hr : 0 ≤ p.val - 2 := by linarith only [hp]
  have hm : 0 ≤ max ‖x‖ ‖y‖ := (norm_nonneg x).trans (le_max_left _ _)
  have hnorm : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ :=
    (norm_sub_le x y).trans (by
      have hx := le_max_left ‖x‖ ‖y‖
      have hy := le_max_right ‖x‖ ‖y‖
      linarith only [hx, hy])
  have hmax : (max ‖x‖ ‖y‖) ^ (p.val - 2) ≤
      ‖x‖ ^ (p.val - 2) + ‖y‖ ^ (p.val - 2) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ (2 * max ‖x‖ ‖y‖) ^ (p.val - 2) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm hr
    _ = _ := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)

/-- Actual Euclidean uniform monotonicity, with no shift or dimension in the
positive constant. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.pFlux_uniform_monotonicity {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (x y : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖x - y‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  have hd : ‖x - y‖ ^ p.val = ‖x - y‖ ^ (p.val - 2) * ‖x - y‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg _) (by linarith only [hp])]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_right (Wiener.Replacement.difference_weight_bound p hp x y)
    (sq_nonneg ‖x - y‖)
  have hw := mul_le_mul_of_nonneg_left (Wiener.Replacement.pFlux_weighted_monotonicity p hp x y)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p.val - 2))
  have hb : ‖x - y‖ ^ p.val ≤ (2 * (2 : ℝ) ^ (p.val - 2)) *
      inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
    rw [hd]
    calc
      _ ≤ _ := h
      _ = (2 : ℝ) ^ (p.val - 2) *
          ((‖x‖ ^ (p.val - 2) + ‖y‖ ^ (p.val - 2)) * ‖x - y‖ ^ 2) := by ring
      _ ≤ _ := hw
      _ = _ := by ring
  change (1 / (2 * (2 : ℝ) ^ (p.val - 2))) * _ ≤ _
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ (mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _))).mpr (by simpa only [mul_comm] using hb)

/-- Uniform shifted monotonicity is proved before any time averaging. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedFlux_uniform_monotonicity {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (a ξ η : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖ξ - η‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ - PParabolic.Equation.Internal.Replacement.shiftedFlux p a η) (ξ - η) := by
  simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using
    PParabolic.Equation.Internal.Replacement.pFlux_uniform_monotonicity p hp (a + ξ) (a + η)

/-- Source coercivity with a positive constant independent of the rough shift. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedFlux_coercive {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (a ξ : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖ξ‖ ^ p.val ≤ inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a ξ) ξ := by
  simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux_zero, sub_zero] using
    PParabolic.Equation.Internal.Replacement.shiftedFlux_uniform_monotonicity p hp a ξ 0

/-- The scalar line derivative of the literal Bregman energy. -/
private theorem hasDerivAt_shiftedEnergy_line {n : ℕ} (p : PParabolic.Exponent)
    (a ξ : PParabolic.HilbertVec n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => PParabolic.Equation.Internal.Replacement.shiftedEnergy p a (t • ξ))
      (inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a (s • ξ)) ξ) s := by
  have h := ((PParabolic.Equation.Internal.hasDerivAt_gradient_energy p a ξ s).sub_const
    (PParabolic.Analysis.Internal.euclideanPEnergy p a)).sub
    ((hasDerivAt_id s).mul_const (inner ℝ (PParabolic.Equation.pFlux p a) ξ))
  simpa only [PParabolic.Equation.Internal.Replacement.shiftedEnergy, PParabolic.Analysis.Internal.euclideanPEnergy, PParabolic.Equation.Internal.Replacement.shiftedFlux, inner_sub_left,
    inner_smul_right, id_eq, one_mul] using! h

/-- The Bregman energy is the integral of its actual shifted flux along the
segment, including the origin. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedEnergy_eq_integral {n : ℕ} (p : PParabolic.Exponent)
    (a ξ : PParabolic.HilbertVec n) :
    PParabolic.Equation.Internal.Replacement.shiftedEnergy p a ξ =
      ∫ s : ℝ in 0..1, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a (s • ξ)) ξ := by
  have hc : Continuous (fun s : ℝ => inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a (s • ξ)) ξ) :=
    ((PParabolic.Equation.Internal.Replacement.continuous_shiftedFlux p a).comp (continuous_id.smul continuous_const)).inner
      continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => Wiener.Replacement.hasDerivAt_shiftedEnergy_line p a ξ s) (hc.intervalIntegrable 0 1)
  simpa only [one_smul, zero_smul, PParabolic.Equation.Internal.Replacement.shiftedEnergy_zero, sub_zero] using hi.symm

/-- Uniform monotonicity on a ray gives the source `s^(p-1)` bound. -/
private theorem shiftedFlux_ray_coercive {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a ξ : PParabolic.HilbertVec n) {s : ℝ} (hs : 0 < s) :
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * s ^ (p.val - 1) * ‖ξ‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a (s • ξ)) ξ := by
  have h := PParabolic.Equation.Internal.Replacement.shiftedFlux_coercive p hp a (s • ξ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    Real.mul_rpow hs.le (norm_nonneg _), inner_smul_right] at h
  have he : s ^ p.val = s * s ^ (p.val - 1) := by
    calc
      _ = s ^ (1 + (p.val - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hs, Real.rpow_one]
  rw [he] at h
  apply (mul_le_mul_iff_right₀ hs).mp
  nlinarith only [h]

/-- Shift-independent Bregman coercivity. The coefficient is fixed by p alone;
the shift may be arbitrary and unbounded. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.shiftedEnergy_coercive {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a ξ : PParabolic.HilbertVec n) :
    (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * ‖ξ‖ ^ p.val ≤ PParabolic.Equation.Internal.Replacement.shiftedEnergy p a ξ := by
  have hc : Continuous (fun s : ℝ => inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p a (s • ξ)) ξ) :=
    ((PParabolic.Equation.Internal.Replacement.continuous_shiftedFlux p a).comp (continuous_id.smul continuous_const)).inner
      continuous_const
  have hr := Real.continuous_rpow_const (show 0 ≤ p.val - 1 by linarith only [hp])
  have hb : Continuous (fun s : ℝ =>
      PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * s ^ (p.val - 1) * ‖ξ‖ ^ p.val) :=
    (continuous_const.mul (hr.comp continuous_id)).mul continuous_const
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hb.intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1)
    (fun s hs => Wiener.Replacement.shiftedFlux_ray_coercive p hp a ξ hs.1)
  rw [← PParabolic.Equation.Internal.Replacement.shiftedEnergy_eq_integral] at h
  have hi : (∫ s : ℝ in 0..1,
      PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * s ^ (p.val - 1) * ‖ξ‖ ^ p.val) =
      (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * ‖ξ‖ ^ p.val := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith only [hp]))]
    simp only [sub_add_cancel, Real.one_rpow, Real.zero_rpow p.pos.ne', sub_zero]
    ring
  exact hi ▸ h

/-- In particular the integrand is nonnegative at every shift and vector. -/
private theorem shiftedEnergy_nonneg {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (a ξ : PParabolic.HilbertVec n) : 0 ≤ PParabolic.Equation.Internal.Replacement.shiftedEnergy p a ξ :=
  (mul_nonneg (div_nonneg (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p).le p.pos.le)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans (PParabolic.Equation.Internal.Replacement.shiftedEnergy_coercive p hp a ξ)

/-- A dimension-independent midpoint bound, derived from the produced Bregman
coercivity rather than assumed as an input to minimization. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.euclideanMidpointDefect_coercive {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (x y : PParabolic.HilbertVec n) :
    ((PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p / p.val) * (1 / 2 : ℝ) ^ p.val) *
      ‖x - y‖ ^ p.val ≤ PParabolic.Analysis.Internal.euclideanMidpointDefect p x y := by
  let m := (1 / 2 : ℝ) • (x + y)
  have hx : m + (1 / 2 : ℝ) • (x - y) = x := by dsimp [m]; module
  have hy : m + -((1 / 2 : ℝ) • (x - y)) = y := by dsimp [m]; module
  have hid : PParabolic.Analysis.Internal.euclideanMidpointDefect p x y =
      (PParabolic.Equation.Internal.Replacement.shiftedEnergy p m ((1 / 2 : ℝ) • (x - y)) +
        PParabolic.Equation.Internal.Replacement.shiftedEnergy p m (-((1 / 2 : ℝ) • (x - y)))) / 2 := by
    simp only [PParabolic.Equation.Internal.Replacement.shiftedEnergy, hx, hy, inner_neg_right, PParabolic.Analysis.Internal.euclideanMidpointDefect, m]
    ring
  have h₁ := PParabolic.Equation.Internal.Replacement.shiftedEnergy_coercive p hp m ((1 / 2 : ℝ) • (x - y))
  have h₂ := PParabolic.Equation.Internal.Replacement.shiftedEnergy_coercive p hp m (-((1 / 2 : ℝ) • (x - y)))
  simp only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg (x - y))] at h₁ h₂
  rw [hid]
  linarith only [h₁, h₂]

end Wiener.Replacement

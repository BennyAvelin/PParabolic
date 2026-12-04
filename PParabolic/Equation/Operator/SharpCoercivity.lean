/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Operator.Euler.Equation
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.L2Space
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Sharp dimension-independent monotonicity of the Euclidean p-flux. -/
theorem _root_.PParabolic.pLaplace_strongly_monotone (p : PParabolic.Exponent) (hp : 2 ≤ p.val)
    (n : ℕ) (x y : PParabolic.HilbertVec n) :
    (2 : ℝ)^(2-p.val) * ‖x-y‖^p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p x-PParabolic.Equation.pFlux p y) (x-y) := by
  rcases hp.eq_or_lt with he | hp
  · simp only [PParabolic.Equation.pFlux, ← he, sub_self, Real.rpow_zero, one_smul,
      Real.rpow_two, one_mul, real_inner_self_eq_norm_sq, le_refl]
  let a := ‖x‖
  let b := ‖y‖
  let d := ‖x-y‖
  let A := a^(p.val-2)
  let B := b^(p.val-2)
  let c := inner ℝ x y
  let I := inner ℝ (PParabolic.Equation.pFlux p x-PParabolic.Equation.pFlux p y) (x-y)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hsum : d ≤ a+b := norm_sub_le x y
  have hc : -(a*b) ≤ c := neg_le_of_abs_le (abs_real_inner_le_norm x y)
  have hmono : 0 ≤ (a-b)*(A-B) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
        (sub_nonpos.mpr (Real.rpow_le_rpow ha hab (by linarith)))
    · exact mul_nonneg (sub_nonneg.mpr hba)
        (sub_nonneg.mpr (Real.rpow_le_rpow hb hba (by linarith)))
  have hprod : 0 ≤ (a-b)*(A-B)*(a*b+c) := mul_nonneg hmono (by linarith)
  have hI : I = a^2*A+b^2*B-(A+B)*c := by
    dsimp [I, A, B, a, b, c]
    simp only [PParabolic.Equation.pFlux, inner_sub_left, inner_sub_right, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm y x, starRingEnd_apply, star_trivial]
    ring
  have hd2 : d^2 = a^2+b^2-2*c := by
    dsimp [d, a, b, c]
    nlinarith only [norm_sub_sq_real x y]
  have hgeometry : (a*A+b*B)*d^2 ≤ I*(a+b) := by
    rw [hI, hd2]
    nlinarith only [hprod]
  have hpa : a^(p.val-1) = a*A := by
    dsimp [A]
    rw [show p.val-1 = (p.val-2)+1 by ring, Real.rpow_add_one' ha (by linarith)]
    ring
  have hpb : b^(p.val-1) = b*B := by
    dsimp [B]
    rw [show p.val-1 = (p.val-2)+1 by ring, Real.rpow_add_one' hb (by linarith)]
    ring
  have hjensen : (a+b)^(p.val-1) ≤ (2 : ℝ)^(p.val-2)*(a*A+b*B) := by
    have hj := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨a,ha⟩ : NNReal) (⟨b,hb⟩ : NNReal)
      (p := p.val-1) (by linarith)
    have hh : (a+b)^(p.val-1) ≤ (2 : ℝ)^(p.val-1-1)*(a^(p.val-1)+b^(p.val-1)) := by
      exact_mod_cast hj
    simpa only [show p.val-1-1 = p.val-2 by ring, hpa, hpb] using hh
  have hcoef : (2 : ℝ)^(2-p.val) * (2 : ℝ)^(p.val-2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num [sub_add_sub_cancel]
  have hscalar : (2 : ℝ)^(2-p.val)*(a+b)^(p.val-2)*(a+b) ≤ a*A+b*B := by
    have hh := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2-p.val))
    rw [← mul_assoc, hcoef, one_mul] at hh
    rwa [show p.val-1 = (p.val-2)+1 by ring,
      Real.rpow_add_one' (add_nonneg ha hb) (by linarith), ← mul_assoc] at hh
  have hbound : (2 : ℝ)^(2-p.val)*d^(p.val-2)*(a+b) ≤ a*A+b*B := by
    apply le_trans _ hscalar
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hsum (by linarith))
        (Real.rpow_nonneg (by norm_num) _)) (add_nonneg ha hb)
  have hdP : d^p.val = d^(p.val-2)*d^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add' hd (by linarith)]
    congr 1
    ring
  by_cases hs : a+b = 0
  · have hx : x = 0 := norm_eq_zero.mp (by dsimp [a] at *; linarith only [ha,hb,hs])
    have hy : y = 0 := norm_eq_zero.mp (by dsimp [b] at *; linarith only [ha,hb,hs])
    subst x
    subst y
    simp [PParabolic.Equation.pFlux, Real.zero_rpow (by linarith : p.val ≠ 0)]
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs))).mp
    change (2 : ℝ)^(2-p.val)*d^p.val*(a+b) ≤ I*(a+b)
    calc
      _ = ((2 : ℝ)^(2-p.val)*d^(p.val-2)*(a+b))*d^2 := by rw [hdP]; ring
      _ ≤ (a*A+b*B)*d^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg d)
      _ ≤ _ := hgeometry
end Wiener
namespace Wiener.Necessity
theorem _root_.PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity (p : PParabolic.Exponent) (hp : 2 < p.val)
    (n : ℕ) (xi eta : PParabolic.HilbertVec n) :
    (2 : ℝ)^(2-p.val) * ‖xi-eta‖^p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p xi-PParabolic.Equation.pFlux p eta) (xi-eta) := by
  exact PParabolic.pLaplace_strongly_monotone p hp.le n xi eta
end Wiener.Necessity

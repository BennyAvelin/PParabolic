/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Euler.FluxCalculus
namespace Wiener
end Wiener


/-! Singular unregularized flux monotonicity. -/

public section

namespace Wiener

private theorem radial_bound (p : PParabolic.Exponent) (hp : p.val < 2)
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (p.val - 1) * a ^ (p.val - 2) * (a - b) ≤
      a ^ (p.val - 1) - b ^ (p.val - 1) := by
  by_cases h : b = a
  · subst b
    simp only [sub_self, mul_zero, le_refl]
  have hlt : b < a := lt_of_le_of_ne hba h
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ => x ^ (p.val - 1))
    (fun x : ℝ => (p.val - 1) * x ^ ((p.val - 1) - 1)) hlt
    ((Real.continuous_rpow_const (by linarith only [p.one_lt])).continuousOn)
    (by
      intro x hx
      exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_le_of_lt hb hx.1))))
  have hcpos : 0 < c := lt_of_le_of_lt hb hc.1
  have hpow : a ^ (p.val - 2) ≤ c ^ ((p.val - 1) - 1) := by
    convert Real.rpow_le_rpow_of_nonpos (z := p.val - 2) hcpos hc.2.le (by linarith only [hp]) using 1; ring_nf
  have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ p.val - 1 by linarith only [p.one_lt])
  rw [hderiv] at hm
  have hd : 0 < a - b := sub_pos.mpr hlt
  have hm' := mul_le_mul_of_nonneg_right hm hd.le
  rw [div_mul_cancel₀ _ (ne_of_gt hd)] at hm'
  exact hm'

private theorem weighted_ordered {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (x y : PParabolic.HilbertVec n) (hy : y ≠ 0) (hxy : ‖y‖ ≤ ‖x‖) :
    (p.val - 1) * ‖x - y‖ ^ 2 *
      (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ ((p.val - 2) / 2) ≤
      inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y) (x - y) := by
  let a := ‖x‖
  let b := ‖y‖
  let q := p.val - 2
  let k := (p.val - 1) * (a ^ 2 + b ^ 2) ^ (q / 2)
  have hb : 0 < b := norm_pos_iff.mpr hy
  have ha : 0 < a := hb.trans_le hxy
  have hq : q < 0 := by dsimp [q]; linarith only [hp]
  have hpa : a ^ q * a = a ^ (p.val - 1) := by
    calc
      a ^ q * a = a ^ q * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ (q + 1) := (Real.rpow_add ha _ _).symm
      _ = _ := by dsimp [q]; congr 1; ring
  have hpb : b ^ q * b = b ^ (p.val - 1) := by
    calc
      b ^ q * b = b ^ q * b ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = b ^ (q + 1) := (Real.rpow_add hb _ _).symm
      _ = _ := by dsimp [q]; congr 1; ring
  have hA : (a ^ 2 + b ^ 2) ^ (q / 2) ≤ a ^ q := by
    have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha)
      (show a ^ 2 ≤ a ^ 2 + b ^ 2 by nlinarith [sq_nonneg b])
      (show q / 2 ≤ 0 by linarith only [hq])
    have he : (a ^ 2) ^ (q / 2) = a ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]
      congr 1
      ring
    simpa only [he] using h
  have hB : (a ^ 2 + b ^ 2) ^ (q / 2) ≤ b ^ q := by
    have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hb)
      (show b ^ 2 ≤ a ^ 2 + b ^ 2 by nlinarith [sq_nonneg a])
      (show q / 2 ≤ 0 by linarith only [hq])
    have he : (b ^ 2) ^ (q / 2) = b ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
      congr 1
      ring
    simpa only [he] using h
  have hp0 : 0 ≤ p.val - 1 := by linarith only [p.one_lt]
  have hp1 : p.val - 1 ≤ 1 := by linarith only [hp]
  have hKa : k ≤ a ^ q := by
    calc
      k ≤ (p.val - 1) * a ^ q := mul_le_mul_of_nonneg_left hA hp0
      _ ≤ a ^ q := by nlinarith [Real.rpow_nonneg ha.le q]
  have hKb : k ≤ b ^ q := by
    calc
      k ≤ (p.val - 1) * b ^ q := mul_le_mul_of_nonneg_left hB hp0
      _ ≤ b ^ q := by nlinarith [Real.rpow_nonneg hb.le q]
  have hr := radial_bound p hp hb.le hxy
  have hr' : k * (a - b) ≤ a ^ (p.val - 1) - b ^ (p.val - 1) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hp0) (sub_nonneg.mpr hxy)
    exact h.trans hr
  have hc : inner ℝ x y ≤ a * b := (le_abs_self _).trans (abs_real_inner_le_norm x y)
  have hgap : 0 ≤ a * b - inner ℝ x y := sub_nonneg.mpr hc
  have hrad := mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hxy)
  have hang := mul_le_mul_of_nonneg_right (add_le_add hKa hKb) hgap
  rw [norm_sub_sq_real]
  simp only [PParabolic.Equation.pFlux, inner_sub_left, inner_sub_right, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm y x, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x y]
  change (p.val - 1) * (a ^ 2 - 2 * inner ℝ x y + b ^ 2) *
      (a ^ 2 + b ^ 2) ^ (q / 2) ≤
      a ^ q * a ^ 2 - b ^ q * inner ℝ x y -
        (a ^ q * inner ℝ x y - b ^ q * b ^ 2)
  dsimp [k] at hrad hang
  rw [← hpa, ← hpb] at hrad
  nlinarith only [hrad, hang]

private theorem weighted_zero {n : ℕ} (p : PParabolic.Exponent) (hp : p.val < 2)
    (x : PParabolic.HilbertVec n) :
    (p.val - 1) * ‖x - 0‖ ^ 2 *
      (‖x‖ ^ 2 + ‖(0 : PParabolic.HilbertVec n)‖ ^ 2) ^ ((p.val - 2) / 2) ≤
      inner ℝ (PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p 0) (x - 0) := by
  by_cases hx : x = 0
  · simp [hx, PParabolic.Equation.pFlux]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : (‖x‖ ^ 2) ^ ((p.val - 2) / 2) = ‖x‖ ^ (p.val - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  simp [PParabolic.Equation.pFlux, he]
  rw [inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]
  have hh : p.val - 1 ≤ 1 := by linarith only [hp]
  have hn : 0 ≤ ‖x‖ ^ (p.val - 2) * ‖x‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (sq_nonneg _)
  nlinarith only [hh, hn]

/-- Weighted monotonicity for the singular unregularized `p`-flux. -/
theorem _root_.PParabolic.Equation.Internal.pFlux_singular_weighted_monotonicity {m : ℕ} (_hm : 1 ≤ m)
    (p : PParabolic.Exponent) (hp : p.val < 2) (U V : PParabolic.HilbertVec m)
    (_hUV : 0 < ‖U‖ ^ 2 + ‖V‖ ^ 2) :
    (p.val - 1) * ‖U - V‖ ^ 2 *
      (‖U‖ ^ 2 + ‖V‖ ^ 2) ^ ((p.val - 2) / 2) ≤
      inner ℝ (PParabolic.Equation.pFlux p U - PParabolic.Equation.pFlux p V) (U - V) := by
  rcases le_total ‖V‖ ‖U‖ with h | h
  · by_cases hv : V = 0
    · subst V
      exact Wiener.weighted_zero p hp U
    · exact Wiener.weighted_ordered p hp U V hv h
  · have hs : (p.val - 1) * ‖V - U‖ ^ 2 *
        (‖V‖ ^ 2 + ‖U‖ ^ 2) ^ ((p.val - 2) / 2) ≤
        inner ℝ (PParabolic.Equation.pFlux p V - PParabolic.Equation.pFlux p U) (V - U) := by
      by_cases hu : U = 0
      · subst U
        exact Wiener.weighted_zero p hp V
      · exact Wiener.weighted_ordered p hp V U hu h
    have hpair : inner ℝ (PParabolic.Equation.pFlux p V - PParabolic.Equation.pFlux p U) (V - U) =
        inner ℝ (PParabolic.Equation.pFlux p U - PParabolic.Equation.pFlux p V) (U - V) := by
      rw [← neg_sub (PParabolic.Equation.pFlux p U) (PParabolic.Equation.pFlux p V), ← neg_sub U V]
      simp only [inner_neg_left, inner_neg_right, neg_neg]
    rw [hpair, norm_sub_rev, add_comm (‖V‖ ^ 2)] at hs
    exact hs

end Wiener

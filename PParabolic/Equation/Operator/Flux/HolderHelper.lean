/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Operator.Flux.Regularized
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
namespace Wiener
end Wiener


/-! The dimension-independent sharp Hölder bound for the unregularized flux. -/

public section

namespace Wiener

theorem _root_.PParabolic.Equation.Internal.pFlux_eq_self_of_two {n : ℕ} (p : PParabolic.Exponent) (hp : p.val = 2)
    (x : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p x = x := by
  simp only [PParabolic.Equation.pFlux, hp, sub_self, Real.rpow_zero, one_smul]

private theorem norm_pFlux_eq {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x‖ = ‖x‖ ^ (p.val - 1) := by
  by_cases hx : x = 0
  · simp only [hx, PParabolic.Equation.Internal.pFlux_zero, norm_zero, Real.zero_rpow (sub_pos.mpr p.one_lt).ne']
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [PParabolic.Equation.pFlux, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc
      ‖x‖ ^ (p.val - 2) * ‖x‖ = ‖x‖ ^ (p.val - 2) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ (p.val - 2 + 1) := (Real.rpow_add hpos _ _).symm
      _ = ‖x‖ ^ (p.val - 1) := by congr 1; ring

private theorem pFlux_holder_of_two {n : ℕ} (p : PParabolic.Exponent) (hp : p.val = 2)
    (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ = 2 ^ (2 - p.val) * ‖x - y‖ ^ (p.val - 1) := by
  rw [PParabolic.Equation.Internal.pFlux_eq_self_of_two p hp, PParabolic.Equation.Internal.pFlux_eq_self_of_two p hp, hp]
  norm_num

private theorem pFlux_holder_zero {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (x : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p 0‖ ≤ 2 ^ (2 - p.val) * ‖x - 0‖ ^ (p.val - 1) := by
  simp only [PParabolic.Equation.Internal.pFlux_zero, sub_zero, norm_pFlux_eq]
  have hfactor : 1 ≤ (2 : ℝ) ^ (2 - p.val) :=
    Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp)
  have hnorm : 0 ≤ ‖x‖ ^ (p.val - 1) := Real.rpow_nonneg (norm_nonneg x) _
  nlinarith

private theorem pFlux_holder_zero_left {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (x : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p 0 - PParabolic.Equation.pFlux p x‖ ≤ 2 ^ (2 - p.val) * ‖0 - x‖ ^ (p.val - 1) := by
  simpa only [PParabolic.Equation.Internal.pFlux_zero, zero_sub, sub_zero, norm_neg] using pFlux_holder_zero p hp x

private theorem holder_scalar_endpoint_zero (α t : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 - t ^ α) ^ 2 ≤ (2 : ℝ) ^ (2 - 2 * α) * ((1 - t) ^ 2) ^ α := by
  have htα : t ≤ t ^ α := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 ha1
    simpa only [Real.rpow_one] using h
  have hαle : t ^ α ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.le ht1 ha.le
  have hbase : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hbasepow : 1 - t ≤ (1 - t) ^ α := by
    by_cases h : 1 - t = 0
    · simp only [h, Real.zero_rpow ha.ne', le_refl]
    · have hh := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hbase (Ne.symm h))
        (by linarith only [ht.le]) ha1
      simpa only [Real.rpow_one] using hh
  have hfactor : 1 ≤ (2 : ℝ) ^ (2 - 2 * α) :=
    Real.one_le_rpow (by norm_num) (by linarith only [ha1])
  have hpow : ((1 - t) ^ 2) ^ α = ((1 - t) ^ α) ^ 2 := by
    calc
      _ = (1 - t) ^ ((2 : ℝ) * α) := by rw [Real.rpow_mul hbase]; norm_num [Real.rpow_natCast]
      _ = (1 - t) ^ (α * (2 : ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul hbase]; norm_num [Real.rpow_natCast]
  rw [hpow]
  have hpnonneg : 0 ≤ (1 - t) ^ α := Real.rpow_nonneg hbase _
  have hsquare : (1 - t ^ α) ^ 2 ≤ ((1 - t) ^ α) ^ 2 := by
    nlinarith only [htα, hαle, hbasepow, hpnonneg, sq_nonneg ((1 - t) ^ α - (1 - t ^ α))]
  exact hsquare.trans (le_mul_of_one_le_left (sq_nonneg _) hfactor)

private theorem norm_pFlux_sub_sq {n : ℕ} (p : PParabolic.Exponent) (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ^ 2 =
      (‖x‖ ^ (p.val - 1)) ^ 2 -
      2 * (‖x‖ ^ (p.val - 2)) * (‖y‖ ^ (p.val - 2)) * inner ℝ x y +
      (‖y‖ ^ (p.val - 1)) ^ 2 := by
  rw [norm_sub_sq_real, norm_pFlux_eq, norm_pFlux_eq]
  simp only [PParabolic.Equation.pFlux, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

private theorem holder_scalar_endpoint_two (α t : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (ht : 0 < t) :
    (1 - t ^ α) ^ 2 + 2 * t ^ α * 2 ≤
      (2 : ℝ) ^ (2 - 2 * α) * ((1 - t) ^ 2 + 2 * t * 2) ^ α := by
  have hmid := (Real.concaveOn_rpow ha.le ha1).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show t ∈ Set.Ici 0 from ht.le)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [Real.one_rpow, smul_eq_mul] at hmid
  have he : (1 : ℝ) / 2 * 1 + 1 / 2 * t = (1 + t) / 2 := by ring
  rw [he, Real.div_rpow (by linarith only [ht.le]) (by norm_num)] at hmid
  have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 1 + t ^ α ≤ (2 : ℝ) ^ (1 - α) * (1 + t) ^ α := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    field_simp at hmid ⊢
    nlinarith only [hmid]
  have hsum : 0 ≤ 1 + t ^ α := by positivity
  have hright : 0 ≤ (2 : ℝ) ^ (1 - α) * (1 + t) ^ α := by positivity
  have hsquare : (1 + t ^ α) ^ 2 ≤ ((2 : ℝ) ^ (1 - α) * (1 + t) ^ α) ^ 2 := by
    nlinarith only [hh, hsum, hright, sq_nonneg ((2 : ℝ) ^ (1 - α) * (1 + t) ^ α - (1 + t ^ α))]
  have hbase : ((1 - t) ^ 2 + 2 * t * 2) = (1 + t) ^ 2 := by ring
  rw [hbase]
  have hsq : ((1 + t) ^ 2) ^ α = ((1 + t) ^ α) ^ 2 := by
    calc
      _ = (1 + t) ^ ((2 : ℝ) * α) := by rw [Real.rpow_mul (by linarith only [ht.le])]; norm_num [Real.rpow_natCast]
      _ = (1 + t) ^ (α * (2 : ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul (by linarith only [ht.le])]; norm_num [Real.rpow_natCast]
  rw [hsq]
  have hk : (2 : ℝ) ^ (2 - 2 * α) = ((2 : ℝ) ^ (1 - α)) ^ 2 := by
    calc
      _ = (2 : ℝ) ^ ((1 - α) * (2 : ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_natCast]
  rw [hk]
  nlinarith only [hsquare]

private theorem holder_scalar (α t u : ℝ) (ha : 0 < α) (ha1 : α ≤ 1)
    (ht : 0 < t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    (1 - t ^ α) ^ 2 + 2 * t ^ α * u ≤
      (2 : ℝ) ^ (2 - 2 * α) * ((1 - t) ^ 2 + 2 * t * u) ^ α := by
  let d : ℝ := (1 - t) ^ 2
  let e : ℝ := d + 2 * t * 2
  let w : ℝ := u / 2
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : 0 ≤ 1 - w := by dsimp [w]; linarith
  have hd : 0 ≤ d := sq_nonneg _
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hc := (Real.concaveOn_rpow ha.le ha1).2
    (show d ∈ Set.Ici 0 from hd) (show e ∈ Set.Ici 0 from he)
    hw1 hw0 (show 1 - w + w = 1 by ring)
  simp only [smul_eq_mul] at hc
  have harg : (1 - w) * d + w * e = (1 - t) ^ 2 + 2 * t * u := by
    dsimp [d, e, w]; ring
  rw [harg] at hc
  have h0 := holder_scalar_endpoint_zero α t ha ha1 ht ht1
  have h2 := holder_scalar_endpoint_two α t ha ha1 ht
  have hK : 0 ≤ (2 : ℝ) ^ (2 - 2 * α) := Real.rpow_nonneg (by norm_num) _
  have h0' := mul_le_mul_of_nonneg_left h0 hw1
  have h2' := mul_le_mul_of_nonneg_left h2 hw0
  have hc' := mul_le_mul_of_nonneg_left hc hK
  dsimp [d, e, w] at h0' h2' hc'
  nlinarith only [h0', h2', hc']

private theorem pFlux_holder_ordered {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (x y : PParabolic.HilbertVec n) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤ 2 ^ (2 - p.val) * ‖x - y‖ ^ (p.val - 1) := by
  let α : ℝ := p.val - 1
  let r : ℝ := ‖x‖
  let s : ℝ := ‖y‖
  let t : ℝ := s / r
  let u : ℝ := 1 - inner ℝ x y / (r * s)
  have ha : 0 < α := sub_pos.mpr p.one_lt
  have ha1 : α ≤ 1 := by dsimp [α]; linarith
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hs : 0 < s := norm_pos_iff.mpr hy
  have ht : 0 < t := div_pos hs hr
  have ht1 : t ≤ 1 := (div_le_one hr).2 hxy
  have hinner := abs_real_inner_le_norm x y
  have hinner' : |inner ℝ x y| ≤ r * s := hinner
  have hden : 0 < r * s := mul_pos hr hs
  have hu0 : 0 ≤ u := by
    dsimp [u]
    have hh := (abs_le.mp hinner').2
    have hh' : inner ℝ x y / (r * s) ≤ 1 := (div_le_one hden).2 hh
    linarith
  have hu2 : u ≤ 2 := by
    dsimp [u]
    have hh := (abs_le.mp hinner').1
    have hh' : -1 ≤ inner ℝ x y / (r * s) := (le_div_iff₀ hden).2 (by nlinarith only [hh])
    linarith
  have hsrt : s = r * t := by dsimp [t]; field_simp
  have hcross : inner ℝ x y = r * s * (1 - u) := by
    dsimp [u]; field_simp; ring
  have hrpow : r ^ (p.val - 2) * r = r ^ α := by
    calc
      _ = r ^ (p.val - 2) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (p.val - 2 + 1) := (Real.rpow_add hr _ _).symm
      _ = r ^ α := by dsimp [α]; congr 1; ring
  have hspow : s ^ (p.val - 2) * s = s ^ α := by
    calc
      _ = s ^ (p.val - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ (p.val - 2 + 1) := (Real.rpow_add hs _ _).symm
      _ = s ^ α := by dsimp [α]; congr 1; ring
  have hstpow : s ^ α = r ^ α * t ^ α := by
    rw [hsrt, Real.mul_rpow hr.le ht.le]
  have hxid : ‖x - y‖ ^ 2 = r ^ 2 * ((1 - t) ^ 2 + 2 * t * u) := by
    rw [norm_sub_sq_real]
    change r ^ 2 - 2 * inner ℝ x y + s ^ 2 = _
    rw [hcross, hsrt]
    ring
  have hfluxcross : r ^ (p.val - 2) * s ^ (p.val - 2) * inner ℝ x y =
      r ^ α * (r ^ α * t ^ α) * (1 - u) := by
    rw [hcross]
    calc
      _ = (r ^ (p.val - 2) * r) * (s ^ (p.val - 2) * s) * (1 - u) := by ring
      _ = _ := by rw [hrpow, hspow, hstpow]
  have hfid : ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ^ 2 =
      (r ^ α) ^ 2 * ((1 - t ^ α) ^ 2 + 2 * t ^ α * u) := by
    rw [norm_pFlux_sub_sq]
    change (r ^ α) ^ 2 - 2 * (r ^ (p.val - 2)) * (s ^ (p.val - 2)) * inner ℝ x y + (s ^ α) ^ 2 = _
    rw [hstpow]
    have hfc := hfluxcross
    nlinarith only [hfc]
  have hscalar := holder_scalar α t u ha ha1 ht ht1 hu0 hu2
  have hmul := mul_le_mul_of_nonneg_left hscalar (sq_nonneg (r ^ α))
  have hD : 0 ≤ (1 - t) ^ 2 + 2 * t * u := by positivity
  have hpow : (‖x - y‖ ^ 2) ^ α = (r ^ α) ^ 2 * ((1 - t) ^ 2 + 2 * t * u) ^ α := by
    rw [hxid, Real.mul_rpow (sq_nonneg r) hD]
    have hh : (r ^ 2) ^ α = (r ^ α) ^ 2 := by
      calc
        _ = r ^ ((2 : ℝ) * α) := by rw [Real.rpow_mul hr.le]; norm_num [Real.rpow_natCast]
        _ = r ^ (α * (2 : ℝ)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_mul hr.le]; norm_num [Real.rpow_natCast]
    rw [hh]
  have hk : (2 : ℝ) ^ (2 - 2 * α) = ((2 : ℝ) ^ (2 - p.val)) ^ 2 := by
    calc
      _ = (2 : ℝ) ^ ((2 - p.val) * (2 : ℝ)) := by dsimp [α]; congr 1; ring
      _ = _ := by rw [Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_natCast]
  have hnormpow : (‖x - y‖ ^ α) ^ 2 = (‖x - y‖ ^ 2) ^ α := by
    calc
      _ = ‖x - y‖ ^ (α * (2 : ℝ)) := by rw [Real.rpow_mul (norm_nonneg _)]; norm_num [Real.rpow_natCast]
      _ = ‖x - y‖ ^ ((2 : ℝ) * α) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul (norm_nonneg _)]; norm_num [Real.rpow_natCast]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _))).mp
  rw [mul_pow, hnormpow, hpow, hfid]
  rw [hk] at hmul
  nlinarith only [hmul]

/-- The dimension-independent sharp Hölder estimate for the singular flux. -/
theorem _root_.PParabolic.Equation.Internal.pFlux_holder {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.pFlux p x - PParabolic.Equation.pFlux p y‖ ≤ 2 ^ (2 - p.val) * ‖x - y‖ ^ (p.val - 1) := by
  by_cases hx : x = 0
  · subst x
    exact Wiener.pFlux_holder_zero_left p hp y
  by_cases hy : y = 0
  · subst y
    exact Wiener.pFlux_holder_zero p hp x
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact Wiener.pFlux_holder_ordered p hp x y hx hy h
  · rw [norm_sub_rev (PParabolic.Equation.pFlux p x) (PParabolic.Equation.pFlux p y), norm_sub_rev x y]
    exact Wiener.pFlux_holder_ordered p hp y x hy hx h

/-- The zero-parameter regularized flux obeys the same Hölder estimate. -/
private theorem regularizedFlux_zero_holder {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (x y : PParabolic.HilbertVec n) :
    ‖PParabolic.Equation.Internal.regularizedFlux p 0 x - PParabolic.Equation.Internal.regularizedFlux p 0 y‖ ≤
      2 ^ (2 - p.val) * ‖x - y‖ ^ (p.val - 1) := by
  simpa only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using PParabolic.Equation.Internal.pFlux_holder p hp x y

end Wiener

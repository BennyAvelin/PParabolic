/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener


/-! Compactly supported smooth Poincare estimates from integration by parts. -/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

private theorem integral_eq_neg_integral_coord_fderiv
    {n : ℕ} {f : PParabolic.Space n → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (i : Fin n) :
    ∫ x, f x = -∫ x, (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i) * x i := by
  let coord : PParabolic.Space n → ℝ := fun x => x i
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcoord : Differentiable ℝ coord := by dsimp [coord]; fun_prop
  have hcoord' (x : PParabolic.Space n) : (fderiv ℝ coord x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change (fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [ContinuousLinearMap.fderiv]
    simp [PParabolic.FunctionSpaces.Internal.basisVec]
  have hdcont : Continuous (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have h1 := (hdcont.mul hcoord.continuous).integrable_of_hasCompactSupport
    hdc.mul_right (μ := volume)
  have h2 : Integrable (fun x => f x * (fderiv ℝ coord x) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    simpa only [hcoord', mul_one] using hf.continuous.integrable_of_hasCompactSupport hc
  have h3 := (hf.continuous.mul hcoord.continuous).integrable_of_hasCompactSupport
    hc.mul_right (μ := volume)
  simpa only [hcoord', mul_one, coord] using
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => hd x) (fun x _ => hcoord x)

private theorem norm_fderiv_norm_rpow_apply
    {n : ℕ} {f : PParabolic.Space n → ℝ} (hf : Differentiable ℝ f)
    {p : ℝ} (hp : 1 < p) (x : PParabolic.Space n) (v : PParabolic.Space n) :
    ‖(fderiv ℝ (fun y => ‖f y‖ ^ p) x) v‖ =
      p * ‖f x‖ ^ (p - 1) * ‖(fderiv ℝ f x) v‖ := by
  rw [hf.fderiv_norm_rpow hp]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, norm_mul]
  rw [Real.norm_of_nonneg (le_of_lt (zero_lt_one.trans hp)),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hpow : ‖f x‖ ^ (p - 2) * ‖f x‖ = ‖f x‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith : p - 2 + 1 ≠ 0)]
    congr 1
    ring
  calc
    p * ‖f x‖ ^ (p - 2) * (‖(fderiv ℝ f x) v‖ * ‖f x‖) =
        p * (‖f x‖ ^ (p - 2) * ‖f x‖) * ‖(fderiv ℝ f x) v‖ := by ring
    _ = _ := by rw [hpow]

private theorem normLp_eq_integral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by simp [hp.not_ge]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, one_div]

private theorem integral_norm_rpow_mul_le
    {n : ℕ} {μ : Measure (PParabolic.Space n)} {f g : PParabolic.Space n → ℝ}
    {p : ℝ} (hp : 1 < p)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    [IsFiniteMeasureOnCompacts μ] :
    ∫ x, ‖f x‖ ^ (p - 1) * ‖g x‖ ∂μ ≤
      (eLpNorm f (.ofReal p) μ).toReal ^ (p - 1) *
        (eLpNorm g (.ofReal p) μ).toReal := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := .conjExponent hp
  have hpos : 0 < p - 1 := sub_pos.mpr hp
  have hF : Continuous (fun x => ‖f x‖ ^ (p - 1)) :=
    hf.norm.rpow_const (fun _ => Or.inr hpos.le)
  have hFc : HasCompactSupport (fun x => ‖f x‖ ^ (p - 1)) :=
    hfc.comp_left (g := fun t : ℝ => ‖t‖ ^ (p - 1)) (by simp [hpos.ne'])
  have hFmem : MemLp (fun x => ‖f x‖ ^ (p - 1)) (.ofReal q) μ :=
    hF.memLp_of_hasCompactSupport hFc
  have hgmem : MemLp g (.ofReal p) μ := hg.memLp_of_hasCompactSupport hgc
  have hh := integral_mul_norm_le_Lp_mul_Lq hpq.symm hFmem hgmem
  rw [← normLp_eq_integral_rpow hpq.symm.pos hFmem.aestronglyMeasurable,
    ← normLp_eq_integral_rpow hpq.pos hgmem.aestronglyMeasurable] at hh
  have hnorm : eLpNorm (fun x => ‖f x‖ ^ (p - 1)) (.ofReal q) μ =
      eLpNorm f (.ofReal p) μ ^ (p - 1) := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable hpos, ← ENNReal.ofReal_mul hpq.symm.nonneg,
      mul_comm q, hpq.sub_one_mul_conj]
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    hnorm, ENNReal.toReal_rpow] using hh

/-- A compactly supported C1 function satisfies Poincare whenever its support has
one bounded coordinate. The exponent covers the full range `1 < p < ∞`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.smooth_poincare_coord {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin n)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ x ∈ tsupport f, |x i| ≤ R)
    {p : ℝ} (hp : 1 < p) :
    (eLpNorm f (.ofReal p) volume).toReal ≤ p * R *
      (eLpNorm (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) (.ofReal p) volume).toReal := by
  let df : PParabolic.Space n → ℝ := fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  let F : PParabolic.Space n → ℝ := fun x => ‖f x‖ ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hF : ContDiff ℝ 1 F := hf.norm_rpow hp
  have hFc : HasCompactSupport F := hc.comp_left (g := fun t : ℝ => ‖t‖ ^ p) (by simp [hp0.ne'])
  have hdf : Continuous df := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdfc : HasCompactSupport df := hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hweight : Continuous (fun x => ‖f x‖ ^ (p - 1)) :=
    hf.continuous.norm.rpow_const (fun _ => Or.inr (sub_pos.mpr hp).le)
  have hweightc : HasCompactSupport (fun x => ‖f x‖ ^ (p - 1)) :=
    hc.comp_left (g := fun t : ℝ => ‖t‖ ^ (p - 1)) (by simp [(sub_pos.mpr hp).ne'])
  have hprod : Integrable (fun x => ‖f x‖ ^ (p - 1) * ‖df x‖) :=
    (hweight.mul hdf.norm).integrable_of_hasCompactSupport hweightc.mul_right
  have hderivF : Continuous (fun x => (fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hderivFc : HasCompactSupport (fun x => (fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hFc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hcoord : Continuous (fun x : PParabolic.Space n => x i) := by fun_prop
  have hprodF : Integrable (fun x => ‖(fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i) * x i‖) :=
    (hderivF.mul hcoord).norm.integrable_of_hasCompactSupport
      (hderivFc.mul_right.norm)
  have hpoint (x : PParabolic.Space n) :
      ‖(fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i) * x i‖ ≤
        p * R * (‖f x‖ ^ (p - 1) * ‖df x‖) := by
    by_cases hx : x ∈ tsupport f
    · rw [norm_mul, Wiener.norm_fderiv_norm_rpow_apply (hf.differentiable one_ne_zero) hp,
        Real.norm_eq_abs]
      calc
        p * ‖f x‖ ^ (p - 1) * ‖df x‖ * |x i| ≤
            p * ‖f x‖ ^ (p - 1) * ‖df x‖ * R :=
          mul_le_mul_of_nonneg_left (hbound x hx) (by positivity)
        _ = _ := by simp only [Real.norm_eq_abs]; ring
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [norm_mul, Wiener.norm_fderiv_norm_rpow_apply (hf.differentiable one_ne_zero) hp,
        hz, norm_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
      simp
  have hIBP : ∫ x, F x ≤ p * R * ∫ x, ‖f x‖ ^ (p - 1) * ‖df x‖ := by
    calc
      ∫ x, F x = ‖∫ x, F x‖ := by
        rw [Real.norm_of_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _))]
      _ = ‖∫ x, (fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i) * x i‖ := by
        rw [Wiener.integral_eq_neg_integral_coord_fderiv hF hFc i, norm_neg]
      _ ≤ ∫ x, ‖(fderiv ℝ F x) (PParabolic.FunctionSpaces.Internal.basisVec i) * x i‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, p * R * (‖f x‖ ^ (p - 1) * ‖df x‖) :=
        integral_mono hprodF (hprod.const_mul _) hpoint
      _ = _ := integral_const_mul _ _
  let N : ℝ := (eLpNorm f (.ofReal p) volume).toReal
  let M : ℝ := (eLpNorm df (.ofReal p) volume).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have heq : N ^ p = ∫ x, F x := by
    dsimp [N, F]
    rw [Wiener.normLp_eq_integral_rpow hp0 hf.continuous.aestronglyMeasurable,
      ← Real.rpow_mul (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    simp only [Real.norm_eq_abs]
  have hmain : N ^ p ≤ p * R * (N ^ (p - 1) * M) :=
    heq ▸ hIBP.trans (mul_le_mul_of_nonneg_left
      (Wiener.integral_norm_rpow_mul_le hp hf.continuous hc hdf hdfc) (mul_nonneg hp0.le hR))
  by_cases hzero : N = 0
  · simpa only [N, M, hzero] using (mul_nonneg (mul_nonneg hp0.le hR) hM)
  · have hNpos : 0 < N := lt_of_le_of_ne hN (Ne.symm hzero)
    have hpowpos : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hNpos _
    have hfactor : N ^ p = N ^ (p - 1) * N := by
      rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
    rw [hfactor] at hmain
    have hmain' : N ^ (p - 1) * N ≤ N ^ (p - 1) * (p * R * M) := by
      calc
        N ^ (p - 1) * N ≤ p * R * (N ^ (p - 1) * M) := hmain
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ hpowpos).mp hmain'

end Wiener

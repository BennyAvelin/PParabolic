/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.WeakGradientClosure
public import PParabolic.FunctionSpaces.Sobolev.SpatialWeakGradientSmoothing
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convolution
namespace Wiener
end Wiener


/-! Convergence of weak gradients under smooth approximation on the line. -/

@[expose] public section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped ENNReal Topology Convolution

noncomputable section

namespace Wiener

private theorem tendsto_eLpNorm_of_tendsto_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {F : ℕ → α → E} {f : α → E}
    (hF : ∀ k, AEStronglyMeasurable (F k) μ) (hf : AEStronglyMeasurable f μ)
    (hfin : eLpNorm f r μ ≠ ⊤)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - f x) r μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) r μ) atTop (𝓝 (eLpNorm f r μ)) := by
  have hupper : ∀ k, eLpNorm (F k) r μ ≤
      eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    refine (le_of_eq ?_).trans (eLpNorm_add_le hr)
    congr 1
    funext x
    simp only [Pi.add_apply, add_sub_cancel]
  have hneg : ∀ k, eLpNorm (fun x => f x - F k x) r μ =
      eLpNorm (fun x => F k x - f x) r μ := by
    intro k
    rw [show (fun x => f x - F k x) = -(fun x => F k x - f x) by
      funext x; simp only [Pi.neg_apply, neg_sub], eLpNorm_neg]
  have hlower : ∀ k, eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ ≤
      eLpNorm (F k) r μ := by
    intro k
    rw [tsub_le_iff_right]
    calc
      eLpNorm f r μ = eLpNorm (fun x => F k x + (f x - F k x)) r μ := by
        congr 1
        funext x
        abel
      _ ≤ eLpNorm (F k) r μ + eLpNorm (fun x => f x - F k x) r μ :=
        eLpNorm_add_le hr
      _ = _ := by rw [hneg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k => eLpNorm f r μ - eLpNorm (fun x => F k x - f x) r μ)
    (h := fun k => eLpNorm f r μ + eLpNorm (fun x => F k x - f x) r μ)
    ?_ ?_ hlower hupper
  · simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl hfin)
  · simpa only [add_zero] using Tendsto.const_add (eLpNorm f r μ) h

private theorem smooth_line_pointwise_holder
    (p : PParabolic.Exponent) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
  let d : ℝ := 1 + 2 / p.conjugate
  have hp' : 0 < p.conjugate := by
    dsimp [PParabolic.Exponent.conjugate]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hd : 1 < d := by
    dsimp [d]
    have := div_pos (by norm_num : (0 : ℝ) < 2) hp'
    linarith
  have hdp : (d - 1) * p.conjugate = 2 := by
    dsimp [d]
    field_simp
    ring
  let w : ℝ → ℝ := fun y => ‖f y‖ ^ d
  have hw : ContDiff ℝ 1 w := by
    exact (hf.of_le (by norm_num :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).norm_rpow hd
  have hwc : HasCompactSupport w := by
    change HasCompactSupport ((fun z : ℝ => z ^ d) ∘ (fun y => ‖f y‖))
    exact (hfc.norm).comp_left (g := fun z : ℝ => z ^ d) (by
      exact Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hd)))
  have hpoint := HasCompactSupport.enorm_le_lintegral_Ici_deriv hw hwc x
  have hderiv (y : ℝ) :
      ‖deriv w y‖ₑ ≤ ENNReal.ofReal d * ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ := by
    have h := norm_fderiv_norm_rpow_le (f := f) (x := y)
      (hf.differentiable (by norm_num)) hd
    have h' : ‖deriv w y‖ ≤ d * ‖f y‖ ^ (d - 1) * ‖deriv f y‖ := by
      rw [norm_deriv_eq_norm_fderiv, norm_deriv_eq_norm_fderiv]
      simpa [w] using h
    have h'' := ENNReal.ofReal_le_ofReal h'
    rw [ENNReal.ofReal_mul (by positivity :
        0 ≤ d * ‖f y‖ ^ (d - 1)), ENNReal.ofReal_mul (by positivity : 0 ≤ d)] at h''
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f y))
      (by linarith : 0 ≤ d - 1)] at h''
    calc
      ‖deriv w y‖ₑ = ENNReal.ofReal ‖deriv w y‖ := by
        rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal d * (ENNReal.ofReal ‖f y‖ ^ (d - 1)) *
          ENNReal.ofReal ‖deriv f y‖ := h''
      _ = ENNReal.ofReal d * ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ := by
        rw [Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs (f y),
          Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs (deriv f y)]
  have hmul :
      (∫⁻ y in Iic x, ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) ≤
      (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
    let μ := volume.restrict (Iic x)
    let A : ℝ → ℝ≥0∞ := fun y => ‖deriv f y‖ₑ
    let B : ℝ → ℝ≥0∞ := fun y => ‖f y‖ₑ ^ (d - 1)
    have hA : AEMeasurable A μ := by
      exact (hf.continuous_deriv (by norm_num)).aemeasurable.enorm
    have hB : AEMeasurable B μ := by
      change AEMeasurable ((fun z : ℝ≥0∞ => z ^ (d - 1)) ∘
        (fun y : ℝ => ‖f y‖ₑ)) μ
      exact (ENNReal.continuous_rpow_const (y := d - 1)).measurable.comp_aemeasurable
        (hf.continuous.aemeasurable.enorm)
    have hhc : p.val.HolderConjugate p.conjugate := by
      simpa [PParabolic.Exponent.conjugate, Real.conjExponent] using
        (Real.HolderConjugate.conjExponent p.one_lt)
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hhc hA hB
    have hAp : (∫⁻ y in Iic x, A y ^ p.val) ≤ ∫⁻ y, A y ^ p.val := by
      calc
        _ ≤ ∫⁻ y in Set.univ, A y ^ p.val :=
          lintegral_mono_set (μ := volume) (subset_univ (Iic x))
        _ = _ := by simp [Measure.restrict_univ]
    have hBq : (∫⁻ y in Iic x, B y ^ p.conjugate) ≤ ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) := by
      calc
        _ ≤ ∫⁻ y in Set.univ, B y ^ p.conjugate :=
          lintegral_mono_set (μ := volume) (subset_univ (Iic x))
        _ = ∫⁻ y, B y ^ p.conjugate := by simp [Measure.restrict_univ]
        _ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) := by
          apply lintegral_congr_ae
          filter_upwards [] with y
          change (‖f y‖ₑ ^ (d - 1)) ^ p.conjugate = _
          rw [← ENNReal.rpow_mul, hdp]
    dsimp [μ, A, B] at hh
    calc
      _ = ∫⁻ y, A y * B y ∂μ := by simp [μ, A, B, mul_comm]
      _ ≤ (∫⁻ y, A y ^ p.val ∂μ) ^ (1 / p.val) *
          (∫⁻ y, B y ^ p.conjugate ∂μ) ^ (1 / p.conjugate) := hh
      _ ≤ _ := by
        gcongr
        · exact div_nonneg (by norm_num) (le_of_lt p.pos)
  calc
    _ = ‖w x‖ₑ := by
      simp only [w, Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x))
        (le_trans (by norm_num) hd.le)]
      congr 1
      exact (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) d)).symm
    _ ≤ ∫⁻ y in Iic x, ‖deriv w y‖ₑ := hpoint
    _ ≤ ∫⁻ y in Iic x,
        (ENNReal.ofReal d * ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) := by
      apply MeasureTheory.lintegral_mono
      intro y
      exact hderiv y
    _ = ENNReal.ofReal d * ∫⁻ y in Iic x,
        ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ := by
      rw [← lintegral_const_mul' _ _ (by simp : ENNReal.ofReal d ≠ ⊤)]
      congr 1
      funext y
      ring
    _ ≤ _ := by
      calc
        ENNReal.ofReal d *
            (∫⁻ y in Iic x, ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) ≤
            ENNReal.ofReal d *
              ((∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
                (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate)) := by
          gcongr
        _ = _ := by ac_rfl

/-- Pointwise one-dimensional fundamental-theorem/Hölder estimate for a smooth
compactly supported real-valued function. -/
theorem _root_.PParabolic.Regularity.Internal.one_dimensional_smooth_compact_fundamental_theorem_bound
    (p : PParabolic.Exponent) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) := by
  let d : ℝ := 1 + 2 / p.conjugate
  have hp' : 0 < p.conjugate := by
    dsimp [PParabolic.Exponent.conjugate]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hd : 1 < d := by
    dsimp [d]
    have := div_pos (by norm_num : (0 : ℝ) < 2) hp'
    linarith
  have hdpow : d - 1 = 2 / p.conjugate := by
    dsimp [d]
    ring
  let w : ℝ → ℝ := fun y => ‖f y‖ ^ d
  have hw : ContDiff ℝ 1 w := by
    exact (hf.of_le (by norm_num :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).norm_rpow hd
  have hwc : HasCompactSupport w := by
    change HasCompactSupport ((fun z : ℝ => z ^ d) ∘ (fun y => ‖f y‖))
    exact (hfc.norm).comp_left (g := fun z : ℝ => z ^ d) (by
      exact Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hd)))
  have hpoint := HasCompactSupport.enorm_le_lintegral_Ici_deriv hw hwc x
  have hderiv (y : ℝ) :
      ‖deriv w y‖ₑ ≤ ENNReal.ofReal d * ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ := by
    have h := norm_fderiv_norm_rpow_le (f := f) (x := y)
      (hf.differentiable (by norm_num)) hd
    have h' : ‖deriv w y‖ ≤ d * ‖f y‖ ^ (d - 1) * ‖deriv f y‖ := by
      rw [norm_deriv_eq_norm_fderiv, norm_deriv_eq_norm_fderiv]
      simpa [w] using h
    have h'' := ENNReal.ofReal_le_ofReal h'
    rw [ENNReal.ofReal_mul (by positivity :
        0 ≤ d * ‖f y‖ ^ (d - 1)), ENNReal.ofReal_mul (by positivity : 0 ≤ d)] at h''
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f y))
      (by linarith : 0 ≤ d - 1)] at h''
    calc
      ‖deriv w y‖ₑ = ENNReal.ofReal ‖deriv w y‖ := by
        rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal d * (ENNReal.ofReal ‖f y‖ ^ (d - 1)) *
          ENNReal.ofReal ‖deriv f y‖ := h''
      _ = ENNReal.ofReal d * ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ := by
        rw [Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs (f y),
          Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs (deriv f y)]
  calc
    _ = ‖w x‖ₑ := by
      simp only [w, Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x))
        (le_trans (by norm_num) hd.le)]
      congr 1
      exact (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) d)).symm
    _ ≤ ∫⁻ y in Iic x, ‖deriv w y‖ₑ := hpoint
    _ ≤ ∫⁻ y in Iic x,
        (ENNReal.ofReal d * ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) := by
      apply MeasureTheory.lintegral_mono
      intro y
      exact hderiv y
    _ = ENNReal.ofReal d *
        (∫⁻ y in Iic x, ‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) := by
      rw [← lintegral_const_mul' _ _ (by simp : ENNReal.ofReal d ≠ ⊤)]
      congr 1
      funext y
      ring
    _ = ∫⁻ y in Iic x,
        ENNReal.ofReal d * (‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) := by
      rw [lintegral_const_mul' _ _ (by simp : ENNReal.ofReal d ≠ ⊤)]
    _ ≤ ∫⁻ y in Set.univ,
        ENNReal.ofReal d * (‖f y‖ₑ ^ (d - 1) * ‖deriv f y‖ₑ) :=
      lintegral_mono_set (μ := volume) (subset_univ (Iic x))
    _ = ENNReal.ofReal d *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) := by
      simp only [Measure.restrict_univ]
      rw [lintegral_const_mul' _ _ (by simp : ENNReal.ofReal d ≠ ⊤)]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [] with y
      rw [hdpow]

/-- The middle Hölder step in the source's displayed one-dimensional estimate. -/
theorem _root_.PParabolic.Regularity.Internal.one_dimensional_smooth_compact_middle_holder_bound
    (p : PParabolic.Exponent) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
  let B : ℝ → ℝ≥0∞ := fun y => ‖f y‖ₑ ^ (2 / p.conjugate)
  let A : ℝ → ℝ≥0∞ := fun y => ‖deriv f y‖ₑ
  have hp' : 0 < p.conjugate := by
    dsimp [PParabolic.Exponent.conjugate]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hhc : p.val.HolderConjugate p.conjugate := by
    simpa [PParabolic.Exponent.conjugate, Real.conjExponent] using
      (Real.HolderConjugate.conjExponent p.one_lt)
  have hA : AEMeasurable A volume := by
    exact (hf.continuous_deriv (by norm_num)).aemeasurable.enorm
  have hB : AEMeasurable B volume := by
    change AEMeasurable ((fun z : ℝ≥0∞ => z ^ (2 / p.conjugate)) ∘
      (fun y : ℝ => ‖f y‖ₑ)) volume
    exact (ENNReal.continuous_rpow_const (y := 2 / p.conjugate)).measurable.comp_aemeasurable
      (hf.continuous.aemeasurable.enorm)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hA hB
  have hBq : (∫⁻ y, B y ^ p.conjugate) = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) := by
    apply lintegral_congr_ae
    filter_upwards [] with y
    change (‖f y‖ₑ ^ (2 / p.conjugate)) ^ p.conjugate = _
    rw [← ENNReal.rpow_mul]
    have hexp : (2 / p.conjugate) * p.conjugate = (2 : ℝ) := by
      field_simp [ne_of_gt hp']
    rw [hexp]
  have hbase :
      (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
        (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
    calc
      _ = ∫⁻ y, A y * B y := by simp [A, B, mul_comm]
      _ ≤ (∫⁻ y, A y ^ p.val) ^ (1 / p.val) *
          (∫⁻ y, B y ^ p.conjugate) ^ (1 / p.conjugate) := hholder
      _ = _ := by rw [hBq]
  calc
    _ ≤ ENNReal.ofReal (1 + 2 / p.conjugate) *
        ((∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate)) := by
      gcongr
    _ = _ := by ac_rfl

/-! The estimate above is the first, un-Hölderized inequality in the source display. -/
private theorem one_dimensional_smooth_compact_holder_bound
    (p : PParabolic.Exponent) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
        (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) :=
  smooth_line_pointwise_holder p f hf hfc x

/-- The one-dimensional source inequality for a smooth compactly supported
real-valued function, with its source constant and exponents. -/
private theorem one_dimensional_smooth_compact_sobolev
    (p : PParabolic.Exponent) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    (∫⁻ x, ‖f x‖ₑ ^ (3 * p.val)) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
        (∫⁻ x, ‖deriv f x‖ₑ ^ p.val) *
        (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)) ^ p.val := by
  let d : ℝ := 1 + 2 / p.conjugate
  let A : ℝ≥0∞ := ∫⁻ x, ‖deriv f x‖ₑ ^ p.val
  let B : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)
  let C : ℝ≥0∞ := ENNReal.ofReal d * A ^ (1 / p.val) * B ^ (1 / p.conjugate)
  have hp' : 0 < p.conjugate := by
    dsimp [PParabolic.Exponent.conjugate]
    exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hp0 : 0 < p.val := p.pos
  have hqne0 : p.q ≠ 0 := by
    intro hq
    have hv : p.q.toReal = 0 := by simp [hq]
    have : p.val = 0 := by simpa only [PParabolic.Exponent.q_toReal] using hv
    linarith
  have hAfinite : A < ⊤ := by
    have hm : MemLp (deriv f) p.q volume :=
      (hf.continuous_deriv (by norm_num)).memLp_of_hasCompactSupport (hfc.deriv)
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      hqne0 (ENNReal.ofReal_ne_top) hm.eLpNorm_lt_top
    simpa [A, PParabolic.Exponent.q_toReal] using ht
  have hBfinite : B < ⊤ := by
    let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
    have hm : MemLp f pTwo.q volume :=
      hf.continuous.memLp_of_hasCompactSupport hfc
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num [pTwo, PParabolic.Exponent.q]) (ENNReal.ofReal_ne_top) hm.eLpNorm_lt_top
    simpa [B, pTwo, PParabolic.Exponent.q, PParabolic.Exponent.q_toReal] using ht
  have hAne : A ≠ ⊤ := ne_of_lt hAfinite
  have hBne : B ≠ ⊤ := ne_of_lt hBfinite
  have hdpos : 0 < d := by
    dsimp [d]
    have := div_pos (by norm_num : (0 : ℝ) < 2) hp'
    linarith
  have hCne : C ≠ ⊤ := by
    dsimp [C]
    rw [mul_assoc]
    apply ENNReal.mul_ne_top
    · exact ENNReal.ofReal_ne_top
    · apply ENNReal.mul_ne_top
      · exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by norm_num) hp0.le) hAne
      · exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by norm_num) hp'.le) hBne
  have hBpow : B ^ (p.val - 1) * B = B ^ p.val := by
    by_cases hBzero : B = 0
    · rw [hBzero, ENNReal.zero_rpow_of_pos (sub_pos.mpr p.one_lt),
        ENNReal.zero_rpow_of_pos p.pos]
      simp
    · calc
        B ^ (p.val - 1) * B = B ^ (p.val - 1 + 1) := by
          rw [ENNReal.rpow_add (x := B) (p.val - 1) 1 hBzero hBne]
          simp
        _ = B ^ p.val := by congr 1; ring
  have hCpow : C ^ p.val = ENNReal.ofReal d ^ p.val * A * B ^ (p.val - 1) := by
    dsimp [C]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [← ENNReal.rpow_mul]
    have hExp : (1 / p.conjugate) * p.val = p.val - 1 := by
      dsimp [PParabolic.Exponent.conjugate]
      field_simp
    rw [hExp]
  have hsum : d * p.val + 2 = 3 * p.val := by
    dsimp [d, PParabolic.Exponent.conjugate]
    field_simp
    ring
  have hpoint (x : ℝ) :
      ‖f x‖ₑ ^ (3 * p.val) ≤ C ^ p.val * ‖f x‖ₑ ^ (2 : ℝ) := by
    have hholder := one_dimensional_smooth_compact_holder_bound p f hf hfc x
    have hpower := ENNReal.rpow_le_rpow hholder hp0.le
    rw [← ENNReal.rpow_mul] at hpower
    have hxne : ‖f x‖ₑ ≠ ⊤ := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_ne_top
    by_cases hxzero : ‖f x‖ₑ = 0
    · rw [hxzero, ENNReal.zero_rpow_of_pos (mul_pos (by norm_num) p.pos)]
      simp
    calc
      ‖f x‖ₑ ^ (3 * p.val) = ‖f x‖ₑ ^ (d * p.val + 2) := by rw [hsum]
      _ = ‖f x‖ₑ ^ (d * p.val) * ‖f x‖ₑ ^ (2 : ℝ) :=
        ENNReal.rpow_add (x := ‖f x‖ₑ) _ _ hxzero hxne
      _ ≤ C ^ p.val * ‖f x‖ₑ ^ (2 : ℝ) := by gcongr
  have hCpowne : C ^ p.val ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le hCne
  calc
    _ ≤ ∫⁻ x, C ^ p.val * ‖f x‖ₑ ^ (2 : ℝ) :=
      lintegral_mono hpoint
    _ = C ^ p.val * B := by
      rw [lintegral_const_mul' _ _ hCpowne]
    _ = ENNReal.ofReal d ^ p.val * A * B ^ p.val := by
      rw [hCpow]
      calc
        (ENNReal.ofReal d ^ p.val * A * B ^ (p.val - 1)) * B =
            ENNReal.ofReal d ^ p.val * A * (B ^ (p.val - 1) * B) := by ac_rfl
        _ = _ := by rw [hBpow]
    _ = _ := by rfl

private def oneToReal : PParabolic.Space 1 ≃ᵐ ℝ :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)

private def oneHomeo : PParabolic.Space 1 ≃ₜ ℝ :=
  Homeomorph.piUnique (fun _ : Fin 1 => ℝ)

private theorem oneToReal_preserves_volume : MeasurePreserving oneToReal volume volume :=
  volume_preserving_piUnique (fun _ : Fin 1 => ℝ)

private theorem oneToReal_symm_apply (t : ℝ) (i : Fin 1) : oneToReal.symm t i = t := by
  simp [oneToReal]

private theorem line_pullback_smooth (f : PParabolic.Space 1 → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => f (oneToReal.symm t)) := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => fun _ : Fin 1 => t) := by
    fun_prop
  have he (t : ℝ) : oneToReal.symm t = (fun _ : Fin 1 => t) := by
    ext i
    exact oneToReal_symm_apply t i
  have heq : (fun t : ℝ => f (oneToReal.symm t)) =
      f ∘ (fun t : ℝ => fun _ : Fin 1 => t) := by
    funext t
    simp only [Function.comp_apply, he t]
  rw [heq]
  exact hf.comp hm

private theorem deriv_line_pullback (f : PParabolic.Space 1 → ℝ) (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s : ℝ => f (oneToReal.symm s)) t =
      (fderiv ℝ f (oneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
  let L : ℝ →L[ℝ] PParabolic.Space 1 :=
    ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ
  let line : ℝ → PParabolic.Space 1 := fun s => L s
  have hline : HasFDerivAt line L t := L.hasFDerivAt
  have hcomp := (hf (oneToReal.symm t)).hasFDerivAt.comp t hline
  have hcomp' : HasFDerivAt (fun s : ℝ => f (oneToReal.symm s))
      (fderiv ℝ f (oneToReal.symm t) ∘L L) t := by
    convert hcomp using 1 <;> rfl
  have hd := hcomp'.hasDerivAt
  have hL : L 1 = PParabolic.FunctionSpaces.Internal.basisVec 0 := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [L, PParabolic.FunctionSpaces.Internal.basisVec]
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, hL] using hd.deriv

/-- Pointwise Hölder estimate on the project's one-dimensional coordinate
carrier, with the literal coordinate derivative. -/
private theorem one_dimensional_smooth_space_holder_bound
    (p : PParabolic.Exponent) (f : PParabolic.Space 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (x : PParabolic.Space 1) :
    ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) *
        (∫⁻ y : PParabolic.Space 1, ‖(fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val) ^
          (1 / p.val) *
        (∫⁻ y : PParabolic.Space 1, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) := by
  let g : ℝ → ℝ := fun t => f (oneToReal.symm t)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := line_pullback_smooth f hf
  have hgc : HasCompactSupport g := by
    change HasCompactSupport (f ∘ oneHomeo.symm)
    exact hfc.comp_homeomorph oneHomeo.symm
  have hfd (t : ℝ) : deriv g t = (fderiv ℝ f (oneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0) :=
    deriv_line_pullback f (hf.differentiable (by norm_num)) t
  have hgradient :
      (∫⁻ t : ℝ, ‖deriv g t‖ₑ ^ p.val) =
        ∫⁻ y : PParabolic.Space 1, ‖(fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val := by
    calc
      _ = ∫⁻ t : ℝ,
          ‖(fderiv ℝ f (oneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val := by
        apply lintegral_congr_ae
        filter_upwards [] with t
        rw [hfd]
      _ = _ := oneToReal_preserves_volume.symm.lintegral_comp
        (f := fun y : PParabolic.Space 1 => ‖(fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val) (by
          have hcont : Continuous (fun y => (fderiv ℝ f y) (PParabolic.FunctionSpaces.Internal.basisVec 0)) :=
            hf.continuous_fderiv (by norm_num) |>.clm_apply continuous_const
          exact (hcont.measurable.enorm).pow_const _)
  have hvalue :
      (∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ)) =
        ∫⁻ y : PParabolic.Space 1, ‖f y‖ₑ ^ (2 : ℝ) :=
    oneToReal_preserves_volume.symm.lintegral_comp
      (f := fun y : PParabolic.Space 1 => ‖f y‖ₑ ^ (2 : ℝ))
      ((hf.continuous.measurable.enorm).pow_const _)
  have hx : g (oneToReal x) = f x := by
    change f (oneToReal.symm (oneToReal x)) = f x
    rw [oneToReal.symm_apply_apply]
  have h := smooth_line_pointwise_holder p g hg hgc (oneToReal x)
  rw [hx, hgradient, hvalue] at h
  exact h

/-- The one-dimensional smooth estimate transported to the project's `Space 1`
coordinate carrier, with its literal coordinate derivative. -/
private theorem one_dimensional_smooth_space_estimate
    (p : PParabolic.Exponent) (f : PParabolic.Space 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    (∫⁻ x : PParabolic.Space 1, ‖f x‖ₑ ^ (3 * p.val)) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
        (∫⁻ x : PParabolic.Space 1, ‖(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val) *
        (∫⁻ x : PParabolic.Space 1, ‖f x‖ₑ ^ (2 : ℝ)) ^ p.val := by
  let g : ℝ → ℝ := fun t => f (oneToReal.symm t)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    exact line_pullback_smooth f hf
  have hgc : HasCompactSupport g := by
    change HasCompactSupport (f ∘ oneHomeo.symm)
    exact hfc.comp_homeomorph oneHomeo.symm
  have hfd : ∀ t, deriv g t = (fderiv ℝ f (oneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0) := by
    intro t
    exact deriv_line_pullback f (hf.differentiable (by norm_num)) t
  have hvalue : (∫⁻ t : ℝ, ‖g t‖ₑ ^ (3 * p.val)) =
      ∫⁻ x : PParabolic.Space 1, ‖f x‖ₑ ^ (3 * p.val) := by
    exact oneToReal_preserves_volume.symm.lintegral_comp
      (f := fun x : PParabolic.Space 1 => ‖f x‖ₑ ^ (3 * p.val))
      ((hf.continuous.measurable.enorm).pow_const _)
  have hgradient : (∫⁻ t : ℝ, ‖deriv g t‖ₑ ^ p.val) =
      ∫⁻ x : PParabolic.Space 1, ‖(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val := by
    calc
      _ = ∫⁻ t : ℝ, ‖(fderiv ℝ f (oneToReal.symm t)) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val := by
        apply lintegral_congr_ae
        filter_upwards [] with t
        rw [hfd]
      _ = ∫⁻ x : PParabolic.Space 1, ‖(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val :=
        oneToReal_preserves_volume.symm.lintegral_comp
          (f := fun x : PParabolic.Space 1 => ‖(fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val) (by
            have hcont : Continuous (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec 0)) :=
              hf.continuous_fderiv (by norm_num) |>.clm_apply continuous_const
            exact (hcont.measurable.enorm).pow_const _)
  have hvalue2 : (∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x : PParabolic.Space 1, ‖f x‖ₑ ^ (2 : ℝ) := by
    exact oneToReal_preserves_volume.symm.lintegral_comp
      (f := fun x : PParabolic.Space 1 => ‖f x‖ₑ ^ (2 : ℝ))
      ((hf.continuous.measurable.enorm).pow_const _)
  have hs := one_dimensional_smooth_compact_sobolev p g hg hgc
  rw [hvalue, hgradient, hvalue2] at hs
  exact hs

private theorem coordinate_derivative_support_subset {D : Set (PParabolic.Space 1)}
    {f : PParabolic.Space 1 → ℝ} (hsub : tsupport f ⊆ D) (i : Fin 1) :
    Function.support (fun x => (fderiv ℝ f x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ D := by
  intro x hx
  apply hsub
  apply support_fderiv_subset (𝕜 := ℝ) (f := f)
  change fderiv ℝ f x ≠ 0
  intro hz
  apply hx
  simp only [hz, zero_apply]

/-- The actual zero-trace approximants, extended by zero, converge together
with their classical derivatives to the literal zero extensions. -/
theorem _root_.PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_approximants
    {D : Set (PParabolic.Space 1)} (hD : MeasurableSet D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (u.approx k) ∧
      HasCompactSupport (u.approx k) ∧ tsupport (u.approx k) ⊆ D ∧
      D.indicator (u.approx k) = u.approx k ∧
      (∀ i : Fin 1, D.indicator
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
    Tendsto (fun k => eLpNorm
      (fun x => u.approx k x - D.indicator u.toW1pFunction.toFun x)
      p.q volume) atTop (𝓝 0) ∧
    (∀ i : Fin 1, Tendsto (fun k => eLpNorm
      (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
        D.indicator (fun y => u.toW1pFunction.grad y i) x)
      p.q volume) atTop (𝓝 0)) := by
  let fseq : ℕ → PParabolic.Space 1 → ℝ := fun k => u.approx k
  let gseq : ℕ → PParabolic.Space 1 → PParabolic.Space 1 := fun k x i =>
    (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → PParabolic.Space 1 := fun x i =>
    D.indicator (fun y => u.toW1pFunction.grad y i) x
  have hfzero (k : ℕ) (x : PParabolic.Space 1) (hx : x ∉ D) : fseq k x = 0 := by
    by_contra hne
    have hs : x ∈ Function.support (u.approx k) := by
      simpa only [Function.mem_support] using hne
    exact (hx (u.approx_support_subset k (subset_tsupport _ hs))).elim
  have hgzero (k : ℕ) (x : PParabolic.Space 1) (i : Fin 1) (hx : x ∉ D) :
      gseq k x i = 0 := by
    by_contra hne
    have hs : x ∈ Function.support
        (fun z => (fderiv ℝ (u.approx k) z) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      simpa only [Function.mem_support] using hne
    exact (hx (Wiener.coordinate_derivative_support_subset
      (u.approx_support_subset k) i hs)).elim
  have hvalue : Tendsto
      (fun k => eLpNorm (fun x => fseq k x - F x) p.q volume) atTop (𝓝 0) := by
    have heq (k : ℕ) :
        (fun x => fseq k x - F x) =
          D.indicator (fun x => fseq k x - u.toW1pFunction.toFun x) := by
      funext x
      by_cases hx : x ∈ D
      · simp [F, hx]
      · simp [F, hx, hfzero k x hx]
    simp_rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    exact u.tendsto_approx
  have hgradient (i : Fin 1) : Tendsto
      (fun k => eLpNorm (fun x => gseq k x i - G x i) p.q volume)
      atTop (𝓝 0) := by
    have heq (k : ℕ) :
        (fun x => gseq k x i - G x i) =
          D.indicator (fun x => gseq k x i - u.toW1pFunction.grad x i) := by
      funext x
      by_cases hx : x ∈ D
      · simp [G, hx]
      · simp [G, hx, hgzero k x i hx]
    simp_rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    exact u.tendsto_approx_grad i
  refine ⟨?_, hvalue, ?_⟩
  · intro k
    refine ⟨u.approx_smooth k, u.approx_hasCompactSupport k,
      u.approx_support_subset k, ?_, ?_⟩
    · funext x
      by_cases hx : x ∈ D
      · simp [hx]
      · simp only [indicator_of_notMem hx]
        change 0 = fseq k x
        exact (hfzero k x hx).symm
    · intro i
      funext x
      by_cases hx : x ∈ D
      · simp [hx]
      · simp only [indicator_of_notMem hx]
        change 0 = gseq k x i
        exact (hgzero k x i hx).symm
  · intro i
    exact hgradient i

/-- The literal zero extension of an approximation-defined zero-trace slice has
its zero-extended weak derivative on the whole one-dimensional line. -/
theorem _root_.PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_weak_gradient
    {D : Set (PParabolic.Space 1)} (hD : MeasurableSet D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (D.indicator u.toW1pFunction.toFun)
      (fun x i => D.indicator (fun y => u.toW1pFunction.grad y i) x) := by
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → PParabolic.Space 1 := fun x i => D.indicator (fun y => u.toW1pFunction.grad y i) x
  let fseq : ℕ → PParabolic.Space 1 → ℝ := fun k => u.approx k
  let gseq : ℕ → PParabolic.Space 1 → PParabolic.Space 1 := fun k x i =>
    (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hF : MemLp F p.q volume := (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hG : PParabolic.FunctionSpaces.Internal.GradMemLpOn Set.univ p.q G := by
    intro i
    change MemLp (D.indicator (fun y => u.toW1pFunction.grad y i)) p.q
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp i)
  have hfseq (k : ℕ) : MemLp (fseq k) p.q volume :=
    (u.approx_smooth k).continuous.memLp_of_hasCompactSupport (u.approx_hasCompactSupport k)
  have hgseq (k : ℕ) : PParabolic.FunctionSpaces.Internal.GradMemLpOn Set.univ p.q (gseq k) := by
    intro i
    have hc : Continuous (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (u.approx_smooth k).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport
      ((u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hweakseq (k : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fseq k) (gseq k) := by
    intro i
    exact (PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth (u.approx_smooth k)
      (u.approx_hasCompactSupport k) (Set.subset_univ _)) i
  have hfzero (k : ℕ) (x : PParabolic.Space 1) (hx : x ∉ D) : fseq k x = 0 := by
    by_contra hne
    have hs : x ∈ Function.support (u.approx k) := by
      simpa only [Function.mem_support] using hne
    exact (hx (u.approx_support_subset k (subset_tsupport _ hs))).elim
  have hgzero (k : ℕ) (x : PParabolic.Space 1) (i : Fin 1) (hx : x ∉ D) : gseq k x i = 0 := by
    by_contra hne
    have hs : x ∈ Function.support (fun z => (fderiv ℝ (u.approx k) z) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      simpa only [Function.mem_support] using hne
    exact (hx (Wiener.coordinate_derivative_support_subset (u.approx_support_subset k) i hs)).elim
  have hvalue : Tendsto
      (fun k => eLpNorm (fun x => fseq k x - F x) p.q volume) atTop (𝓝 0) := by
    have heq (k : ℕ) : (fun x => fseq k x - F x) = D.indicator (fun x => fseq k x - u.toW1pFunction.toFun x) := by
      funext x
      by_cases hx : x ∈ D
      · simp [F, hx]
      · simp [F, hx, hfzero k x hx]
    simp_rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    exact u.tendsto_approx
  have hgradient (i : Fin 1) : Tendsto
      (fun k => eLpNorm (fun x => gseq k x i - G x i) p.q volume) atTop (𝓝 0) := by
    have heq (k : ℕ) : (fun x => gseq k x i - G x i) =
        D.indicator (fun x => gseq k x i - u.toW1pFunction.grad x i) := by
      funext x
      by_cases hx : x ∈ D
      · simp [G, hx]
      · simp [G, hx, hgzero k x i hx]
    simp_rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
    exact u.tendsto_approx_grad i
  have hF' : MemLp F p.q (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hF
  have hfseq' (k : ℕ) : MemLp (fseq k) p.q (volume.restrict Set.univ) := by
    simpa only [Measure.restrict_univ] using hfseq k
  have hvalue' : Tendsto
      (fun k => eLpNorm (fun x => fseq k x - F x) p.q (volume.restrict Set.univ))
      atTop (𝓝 0) := by simpa only [Measure.restrict_univ] using hvalue
  have hgradient' (i : Fin 1) : Tendsto
      (fun k => eLpNorm (fun x => gseq k x i - G x i) p.q (volume.restrict Set.univ))
      atTop (𝓝 0) := by simpa only [Measure.restrict_univ] using hgradient i
  change PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ F G
  exact PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.of_tendsto_eLpNorm p hF' hG hfseq' hgseq hweakseq hvalue' hgradient' 

/-- The source one-dimensional slice can be mollified globally in both the
source exponent and its independently assumed L2 norm; the classical derivative
of every mollification is the mollification of that same zero-extended weak
slice derivative. -/
private theorem w10p_one_dimensional_zero_extension_mollification
    {D : Set (PParabolic.Space 1)} (hD : MeasurableSet D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2 (volume.restrict D)) :
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (D.indicator u.toW1pFunction.toFun) x - D.indicator u.toW1pFunction.toFun x)
      p.q volume) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (D.indicator u.toW1pFunction.toFun) x - D.indicator u.toW1pFunction.toFun x)
      2 volume) atTop (𝓝 0) ∧
    (∀ k : ℕ, ∀ x : PParabolic.Space 1,
      (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (D.indicator u.toW1pFunction.toFun)) x) (PParabolic.FunctionSpaces.Internal.basisVec 0) =
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
        (D.indicator (fun y => u.toW1pFunction.grad y 0)) x) := by
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
  have hFp : MemLp F p.q volume := (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 u.toW1pFunction.memLp
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hF2 : MemLp F pTwo.q volume := by
    have ht := (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hL2
    simpa [pTwo, PParabolic.Exponent.q] using ht
  have hp2 : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
  have hweak := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_weak_gradient hD p u
  have hwp : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F x - F x)
      p.q volume) atTop (𝓝 0) := by
    exact PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hFp
  have h2 : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F x - F x)
      2 volume) atTop (𝓝 0) := by
    simpa only [hp2] using PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub pTwo hF2
  refine ⟨hwp, ?_, ?_⟩
  · simpa only [hp2] using h2
  · intro k x
    exact PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hFp (hweak 0)
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) x

/-- A mollifier subsequence converges almost everywhere to the literal zero
extension, while retaining all three source norm convergences. -/
theorem _root_.PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_mollifier_subsequence
    {D : Set (PParabolic.Space 1)} (hD : MeasurableSet D) (p : PParabolic.Exponent)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2 (volume.restrict D)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      StrictAnti (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)).val) ∧
      Tendsto (fun k =>
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          (D.indicator (fun y => u.toW1pFunction.grad y 0))) p.q volume)
        atTop (𝓝 (eLpNorm (D.indicator (fun y => u.toW1pFunction.grad y 0)) p.q volume)) ∧
      Tendsto (fun k => eLpNorm
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          (D.indicator u.toW1pFunction.toFun)) 2 volume)
        atTop (𝓝 (eLpNorm (D.indicator u.toW1pFunction.toFun) 2 volume)) ∧
      (∀ᵐ x ∂volume, Tendsto
        (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          (D.indicator u.toW1pFunction.toFun) x)
        atTop (𝓝 (D.indicator u.toW1pFunction.toFun x))) ∧
      Tendsto ((fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator u.toW1pFunction.toFun) x -
          D.indicator u.toW1pFunction.toFun x) p.q volume) ∘ σ) atTop (𝓝 0) ∧
      Tendsto ((fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator u.toW1pFunction.toFun) x -
          D.indicator u.toW1pFunction.toFun x) 2 volume) ∘ σ) atTop (𝓝 0) ∧
      Tendsto ((fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator (fun y => u.toW1pFunction.grad y 0)) x -
          D.indicator (fun y => u.toW1pFunction.grad y 0) x) p.q volume) ∘ σ)
        atTop (𝓝 0) := by
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun y => u.toW1pFunction.grad y 0)
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hFp : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hF2 : MemLp F 2 volume := by
    have ht := (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hL2
    simpa only [F, pTwo, PParabolic.Exponent.q] using ht
  have hGp : MemLp G p.q volume := by
    change MemLp (D.indicator (fun x => u.toW1pFunction.grad x 0)) p.q volume
    exact (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp 0)
  have hvalue : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F x - F x) p.q volume)
      atTop (𝓝 0) := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hFp
  have h2 : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F x - F x) 2 volume)
      atTop (𝓝 0) := by
    have hp2 : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
    simpa only [hp2] using
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub pTwo
        (by simpa only [hp2] using hF2))
  have hgrad : Tendsto (fun k => eLpNorm
      (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) G x - G x) p.q volume)
      atTop (𝓝 0) := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hGp
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F) volume := by
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hFp _).continuous.aestronglyMeasurable
  have hmeasure : TendstoInMeasure volume
      (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F) atTop F :=
    tendstoInMeasure_of_tendsto_eLpNorm
      (ENNReal.ofReal_pos.mpr p.pos).ne' hvalue
  have hmeasG (k : ℕ) : AEStronglyMeasurable
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) G) volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hGp _).continuous.aestronglyMeasurable
  have hnormG : Tendsto (fun k => eLpNorm
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) G) p.q volume)
      atTop (𝓝 (eLpNorm G p.q volume)) :=
    Wiener.tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
      hmeasG hGp.aestronglyMeasurable hGp.eLpNorm_ne_top hgrad
  have hnormF2 : Tendsto (fun k => eLpNorm
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F) 2 volume)
      atTop (𝓝 (eLpNorm F 2 volume)) := by
    exact Wiener.tendsto_eLpNorm_of_tendsto_sub (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      hmeas hF2.aestronglyMeasurable hF2.eLpNorm_ne_top h2
  obtain ⟨σ, hσ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hidx := hσ hij
    change (1 : ℝ) / ((σ j : ℝ) + 1) < (1 : ℝ) / ((σ i : ℝ) + 1)
    apply one_div_lt_one_div_of_lt (by positivity)
    have hn : σ i + 1 < σ j + 1 := Nat.add_lt_add_right hidx 1
    exact_mod_cast hn
  · exact PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.comp hσ.tendsto_atTop
  · convert hnormG.comp hσ.tendsto_atTop using 1
    rfl
  · convert hnormF2.comp hσ.tendsto_atTop using 1
    rfl
  · simpa only [F] using hae
  · simpa only [F] using hvalue.comp hσ.tendsto_atTop
  · simpa only [F] using h2.comp hσ.tendsto_atTop
  · simpa only [G] using hgrad.comp hσ.tendsto_atTop

/-- The smooth pointwise estimate passes to the literal zero extension of the
source slice, almost everywhere, with the source gradient and moments. -/
theorem _root_.PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_pointwise_holder
    (a b : ℝ) (p : PParabolic.Exponent) (D : Set (PParabolic.Space 1))
    (hD : D = {x : PParabolic.Space 1 | x 0 ∈ Ioo a b})
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2 (volume.restrict D)) :
    ∀ᵐ x ∂volume,
      ‖D.indicator u.toW1pFunction.toFun x‖ₑ ^ (1 + 2 / p.conjugate) ≤
        ENNReal.ofReal (1 + 2 / p.conjugate) *
          (∫⁻ y, ‖D.indicator (fun z => u.toW1pFunction.grad z 0) y‖ₑ ^ p.val) ^
            (1 / p.val) *
          (∫⁻ y, ‖D.indicator u.toW1pFunction.toFun y‖ₑ ^ (2 : ℝ)) ^
            (1 / p.conjugate) := by
  have hDopen : IsOpen D := by
    rw [hD]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun z => u.toW1pFunction.grad z 0)
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hFp : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hF2 : MemLp F 2 volume := by
    have ht := (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
    simpa only [F, pTwo, PParabolic.Exponent.q] using ht
  have hp2 : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
  have hGp : MemLp G p.q volume := by
    change MemLp (D.indicator (fun z => u.toW1pFunction.grad z 0)) p.q volume
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp 0)
  have hweak := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_weak_gradient hDmeas p u
  let fk : ℕ → PParabolic.Space 1 → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F
  let gk : ℕ → PParabolic.Space 1 → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) G
  have hfkCont (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fk k) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hFp _
  have hfkCompact (k : ℕ) : HasCompactSupport (fk k) := by
    let K : Set (PParabolic.Space 1) := Set.pi Set.univ (fun _ : Fin 1 => Icc a b)
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hDK : D ⊆ K := by
      intro x hx i hi
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst i
      rw [hD] at hx
      exact Ioo_subset_Icc_self hx
    have hsupport : Function.support F ⊆ K := by
      intro x hx
      have hne : F x ≠ 0 := Function.mem_support.mp hx
      have hxD : x ∈ D := by
        by_contra hnot
        exact hne (by simp [F, hnot])
      exact hDK hxD
    have hFc : HasCompactSupport F := by
      refine HasCompactSupport.intro hK ?_
      intro x hx
      apply Function.notMem_support.mp
      intro hs
      exact hx (hsupport hs)
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1
      (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)).convolution (lsmul ℝ ℝ) hFc
  have hmeasF (k : ℕ) : AEStronglyMeasurable (fk k) volume :=
    (hfkCont k).continuous.aestronglyMeasurable
  have hmeasG (k : ℕ) : AEStronglyMeasurable (gk k) volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hGp _).continuous.aestronglyMeasurable
  have happroxF : Tendsto (fun k => eLpNorm (fun x => fk k x - F x) p.q volume)
      atTop (𝓝 0) := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hFp
  have happroxG : Tendsto (fun k => eLpNorm (fun x => gk k x - G x) p.q volume)
      atTop (𝓝 0) := PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hGp
  have happroxF2 : Tendsto (fun k => eLpNorm (fun x => fk k x - F x) 2 volume)
      atTop (𝓝 0) := by
    simpa only [hp2] using
      (PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub pTwo
        (by simpa only [hp2] using hF2))
  have hnormG : Tendsto (fun k => eLpNorm (gk k) p.q volume) atTop
      (𝓝 (eLpNorm G p.q volume)) :=
    Wiener.tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
      hmeasG hGp.aestronglyMeasurable hGp.eLpNorm_ne_top happroxG
  have hnormF2 : Tendsto (fun k => eLpNorm (fk k) 2 volume) atTop
      (𝓝 (eLpNorm F 2 volume)) :=
    Wiener.tendsto_eLpNorm_of_tendsto_sub (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      hmeasF hF2.aestronglyMeasurable hF2.eLpNorm_ne_top happroxF2
  have hpq0 : p.q ≠ 0 := by
    simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos]
  have hpqtop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  have hnormG' : Tendsto (fun k => eLpNorm' (gk k) p.val volume) atTop
      (𝓝 (eLpNorm' G p.val volume)) := by
    simpa only [fun k => eLpNorm_eq_eLpNorm' hpq0 hpqtop (hmeasG k),
      eLpNorm_eq_eLpNorm' hpq0 hpqtop hGp.aestronglyMeasurable, p.q_toReal] using hnormG
  have hnormF2' : Tendsto (fun k => eLpNorm' (fk k) (2 : ℝ) volume) atTop
      (𝓝 (eLpNorm' F 2 volume)) := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have h2real : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [fun k => eLpNorm_eq_eLpNorm' h2ne0 h2top (hmeasF k),
      eLpNorm_eq_eLpNorm' h2ne0 h2top hF2.aestronglyMeasurable, h2real] using hnormF2
  let Aseq : ℕ → ℝ≥0∞ := fun k => ∫⁻ y, ‖gk k y‖ₑ ^ p.val
  let A : ℝ≥0∞ := ∫⁻ y, ‖G y‖ₑ ^ p.val
  let Bseq : ℕ → ℝ≥0∞ := fun k => ∫⁻ y, ‖fk k y‖ₑ ^ (2 : ℝ)
  let B : ℝ≥0∞ := ∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ)
  have hAseq (k : ℕ) : Aseq k = eLpNorm' (gk k) p.val volume ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have hA : A = eLpNorm' G p.val volume ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have hBseq (k : ℕ) : Bseq k = eLpNorm' (fk k) 2 volume ^ (2 : ℝ) :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)
  have hB : B = eLpNorm' F 2 volume ^ (2 : ℝ) :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)
  have hAtendsto : Tendsto Aseq atTop (𝓝 A) := by
    simpa only [← hAseq, ← hA] using hnormG'.ennrpow_const p.val
  have hBtendsto : Tendsto Bseq atTop (𝓝 B) := by
    simpa only [← hBseq, ← hB] using hnormF2'.ennrpow_const (2 : ℝ)
  have hAfinite : A < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      hpq0 hpqtop hGp.eLpNorm_lt_top
    simpa only [A, p.q_toReal] using ht
  have hBfinite : B < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hF2.eLpNorm_lt_top
    have h2real : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [h2real] using ht
  have hAroot_ne : A ^ (1 / p.val) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg
      (div_nonneg (by norm_num) p.pos.le) (ne_of_lt hAfinite)
  have hBroot_ne : B ^ (1 / p.conjugate) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg
      (div_nonneg (by norm_num) (by
        dsimp [PParabolic.Exponent.conjugate]
        exact (div_pos p.pos (sub_pos.mpr p.one_lt)).le)) (ne_of_lt hBfinite)
  let Dseq : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (1 + 2 / p.conjugate) *
      (Aseq k ^ (1 / p.val) * Bseq k ^ (1 / p.conjugate))
  let Dlim : ℝ≥0∞ := ENNReal.ofReal (1 + 2 / p.conjugate) *
      (A ^ (1 / p.val) * B ^ (1 / p.conjugate))
  have hDseq : Tendsto Dseq atTop (𝓝 Dlim) := by
    dsimp [Dseq, Dlim]
    have hAroot := hAtendsto.ennrpow_const (1 / p.val)
    have hBroot := hBtendsto.ennrpow_const (1 / p.conjugate)
    have hcoefA : Tendsto
        (fun k => ENNReal.ofReal (1 + 2 / p.conjugate) * Aseq k ^ (1 / p.val))
        atTop (𝓝 (ENNReal.ofReal (1 + 2 / p.conjugate) * A ^ (1 / p.val))) := by
      exact ENNReal.Tendsto.const_mul hAroot
        (Or.inr ENNReal.ofReal_ne_top)
    have hcoefAne :
        (ENNReal.ofReal (1 + 2 / p.conjugate) * A ^ (1 / p.val)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAroot_ne
    have hleft := ENNReal.Tendsto.mul hcoefA (Or.inr hBroot_ne)
      hBroot (Or.inr hcoefAne)
    simpa only [mul_assoc] using hleft
  have hpoint (k : ℕ) (x : PParabolic.Space 1) :
      ‖fk k x‖ₑ ^ (1 + 2 / p.conjugate) ≤ Dseq k := by
    have hs := Wiener.one_dimensional_smooth_space_holder_bound p (fk k)
      (hfkCont k) (hfkCompact k) x
    have hAeq : (∫⁻ y, ‖(fderiv ℝ (fk k) y) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val) = Aseq k := by
      apply lintegral_congr_ae
      filter_upwards [] with y
      have hderiv : (fderiv ℝ (fk k) y) (PParabolic.FunctionSpaces.Internal.basisVec 0) = gk k y := by
        exact PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hFp
          (hweak 0)
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) y
      rw [hderiv]
    have hBeq : (∫⁻ y, ‖fk k y‖ₑ ^ (2 : ℝ)) = Bseq k := rfl
    simpa only [Dseq, Aseq, Bseq, hAeq, hBeq, mul_assoc] using hs
  obtain ⟨σ, hσ, _, _, _, _, hae, _, _, _⟩ :=
    PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_mollifier_subsequence hDmeas p u hL2
  filter_upwards [hae] with x hx
  have hleft : Tendsto
      (fun k => ‖fk (σ k) x‖ₑ ^ (1 + 2 / p.conjugate)) atTop
      (𝓝 (‖F x‖ₑ ^ (1 + 2 / p.conjugate))) :=
    (hx.enorm).ennrpow_const (1 + 2 / p.conjugate)
  have hright : Tendsto (fun k => Dseq (σ k)) atTop (𝓝 Dlim) :=
    hDseq.comp hσ.tendsto_atTop
  have hlim := le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall fun k => hpoint (σ k) x)
  simpa only [F, G, A, B, Dlim, mul_assoc] using hlim

private theorem lintegral_moment_indicator {D : Set (PParabolic.Space 1)}
    (hD : MeasurableSet D) (f : PParabolic.Space 1 → ℝ) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x, ‖D.indicator f x‖ₑ ^ r) =
      ∫⁻ x in D, ‖f x‖ₑ ^ r := by
  have hpoint : (fun x => ‖D.indicator f x‖ₑ ^ r) =
      D.indicator (fun x => ‖f x‖ₑ ^ r) := by
    funext x
    by_cases hx : x ∈ D
    · simp [hx]
    · simp [hx, ENNReal.zero_rpow_of_pos hr]
  rw [hpoint, lintegral_indicator hD]

/-- The full one-dimensional zero-trace result for the actual interval slice.
Its conjuncts give the zero-extension approximants and their derivatives,
the literal whole-line weak derivative, source-exponent and L2 mollification
limits with the derivative identity and a convergent subsequence, both smooth
pointwise fundamental-theorem/Hölder inequalities, the almost-everywhere limit
bound, and the resulting interval inequality. -/
theorem _root_.PParabolic.Regularity.Internal.one_dimensional_zero_trace_slice_sobolev
    (a b : ℝ) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space 1))
    (hD : D = {x : PParabolic.Space 1 | x 0 ∈ Ioo a b})
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hL2 : MemLp u.toW1pFunction.toFun 2 (volume.restrict D)) :
    (MemLp (D.indicator u.toW1pFunction.toFun) p.q volume ∧
      PParabolic.FunctionSpaces.Internal.GradMemLpOn Set.univ p.q
        (fun x i => D.indicator (fun y => u.toW1pFunction.grad y i) x) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
        (D.indicator u.toW1pFunction.toFun)
        (fun x i => D.indicator (fun y => u.toW1pFunction.grad y i) x) ∧
      MemLp (D.indicator u.toW1pFunction.toFun) 2 volume) ∧
    ((∀ {ι : Type*} {l : Filter ι}
        (r : ι → PParabolic.Analysis.Internal.SpatialLpMollification.Radius),
        Tendsto (fun i => (r i).val) l (𝓝 0) →
        (Tendsto (fun i => eLpNorm
            (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i)
              (D.indicator u.toW1pFunction.toFun) x -
              D.indicator u.toW1pFunction.toFun x) p.q volume) l (𝓝 0) ∧
          Tendsto (fun i => eLpNorm
            (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i)
              (D.indicator u.toW1pFunction.toFun) x -
              D.indicator u.toW1pFunction.toFun x) 2 volume) l (𝓝 0) ∧
          Tendsto (fun i => eLpNorm
            (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i)
              (D.indicator (fun y => u.toW1pFunction.grad y 0)) x -
              D.indicator (fun y => u.toW1pFunction.grad y 0) x) p.q volume)
            l (𝓝 0))) ∧
      (Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator u.toW1pFunction.toFun) x -
          D.indicator u.toW1pFunction.toFun x) p.q volume) atTop (𝓝 0) ∧
       Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator u.toW1pFunction.toFun) x -
          D.indicator u.toW1pFunction.toFun x) 2 volume) atTop (𝓝 0) ∧
       Tendsto (fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator (fun y => u.toW1pFunction.grad y 0)) x -
          D.indicator (fun y => u.toW1pFunction.grad y 0) x) p.q volume)
        atTop (𝓝 0) ∧
       ((∀ r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
          ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
            (D.indicator u.toW1pFunction.toFun)) ∧
          HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
            (D.indicator u.toW1pFunction.toFun)) ∧
          ∀ x : PParabolic.Space 1,
            (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
              (D.indicator u.toW1pFunction.toFun)) x) (PParabolic.FunctionSpaces.Internal.basisVec 0) =
            PParabolic.Analysis.Internal.SpatialLpMollification.smooth r
              (D.indicator (fun y => u.toW1pFunction.grad y 0)) x) ∧
        (∀ k : ℕ,
          ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
            (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
            (D.indicator u.toW1pFunction.toFun)) ∧
          HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
            (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
            (D.indicator u.toW1pFunction.toFun)) ∧
          ∀ x : PParabolic.Space 1,
            (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth
              (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
              (D.indicator u.toW1pFunction.toFun)) x) (PParabolic.FunctionSpaces.Internal.basisVec 0) =
            PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
              (D.indicator (fun y => u.toW1pFunction.grad y 0)) x)))) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ x : ℝ,
        (‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ∧
        ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 / p.conjugate) * ‖deriv f y‖ₑ) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate) ∧
        ‖f x‖ₑ ^ (1 + 2 / p.conjugate) ≤
          ENNReal.ofReal (1 + 2 / p.conjugate) *
            (∫⁻ y, ‖deriv f y‖ₑ ^ p.val) ^ (1 / p.val) *
            (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / p.conjugate))) ∧
    ((∫⁻ x in D, ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) ≤
        ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
          (∫⁻ x in D,
            ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) *
          (∫⁻ x in D, ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) ^ p.val ∧
      (∫⁻ x in D,
        ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) < ⊤ ∧
      (∫⁻ x in D,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) < ⊤ ∧
      (∫⁻ x in D,
        ‖u.toW1pFunction.toFun x‖ₑ ^ (3 * p.val)) < ⊤) ∧
    (∀ᵐ x ∂volume,
      ‖D.indicator u.toW1pFunction.toFun x‖ₑ ^ (1 + 2 / p.conjugate) ≤
        ENNReal.ofReal (1 + 2 / p.conjugate) *
          (∫⁻ y, ‖D.indicator (fun z => u.toW1pFunction.grad z 0) y‖ₑ ^ p.val) ^
            (1 / p.val) *
          (∫⁻ y, ‖D.indicator u.toW1pFunction.toFun y‖ₑ ^ (2 : ℝ)) ^
            (1 / p.conjugate)) ∧
    ((∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (u.approx k) ∧
      HasCompactSupport (u.approx k) ∧ tsupport (u.approx k) ⊆ D ∧
      D.indicator (u.approx k) = u.approx k ∧
      (∀ i : Fin 1, D.indicator
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) =
          fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
    Tendsto (fun k => eLpNorm
      (fun x => u.approx k x - D.indicator u.toW1pFunction.toFun x)
      p.q volume) atTop (𝓝 0) ∧
    (∀ i : Fin 1, Tendsto (fun k => eLpNorm
      (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) -
        D.indicator (fun y => u.toW1pFunction.grad y i) x)
      p.q volume) atTop (𝓝 0))) ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      StrictAnti (fun k => (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)).val) ∧
      Tendsto (fun k =>
        (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          (D.indicator (fun y => u.toW1pFunction.grad y 0))) p.q volume)
        atTop (𝓝 (eLpNorm (D.indicator (fun y => u.toW1pFunction.grad y 0)) p.q volume)) ∧
      Tendsto (fun k => eLpNorm
        (PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          (D.indicator u.toW1pFunction.toFun)) 2 volume)
        atTop (𝓝 (eLpNorm (D.indicator u.toW1pFunction.toFun) 2 volume)) ∧
      (∀ᵐ x ∂volume, Tendsto
        (fun k => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius (σ k))
          (D.indicator u.toW1pFunction.toFun) x)
        atTop (𝓝 (D.indicator u.toW1pFunction.toFun x))) ∧
      Tendsto ((fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator u.toW1pFunction.toFun) x -
          D.indicator u.toW1pFunction.toFun x) p.q volume) ∘ σ) atTop (𝓝 0) ∧
      Tendsto ((fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator u.toW1pFunction.toFun) x -
          D.indicator u.toW1pFunction.toFun x) 2 volume) ∘ σ) atTop (𝓝 0) ∧
      Tendsto ((fun k => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth
          (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
          (D.indicator (fun y => u.toW1pFunction.grad y 0)) x -
          D.indicator (fun y => u.toW1pFunction.grad y 0) x) p.q volume) ∘ σ)
        atTop (𝓝 0) := by
  let F : PParabolic.Space 1 → ℝ := D.indicator u.toW1pFunction.toFun
  let G : PParabolic.Space 1 → ℝ := D.indicator (fun x => u.toW1pFunction.grad x 0)
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  let s : ℝ := 3 * p.val
  have hDopen : IsOpen D := by
    rw [hD]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hFp : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 u.toW1pFunction.memLp
  have hGp : MemLp G p.q volume := by
    change MemLp (D.indicator (fun x => u.toW1pFunction.grad x 0)) p.q volume
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp 0)
  have hF2 : MemLp F 2 volume := by
    have h := (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 hL2
    simpa only [F, pTwo, PParabolic.Exponent.q] using h
  have hweak := PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_weak_gradient hDmeas p u
  have happrox := Wiener.w10p_one_dimensional_zero_extension_mollification hDmeas p u hL2
  have hGvec : PParabolic.FunctionSpaces.Internal.GradMemLpOn Set.univ p.q
      (fun x i => D.indicator (fun y => u.toW1pFunction.grad y i) x) := by
    intro i
    change MemLp (D.indicator (fun y => u.toW1pFunction.grad y i)) p.q
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hDmeas.nullMeasurableSet).2 (u.toW1pFunction.gradMemLp i)
  let fk : ℕ → PParabolic.Space 1 → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) F
  let gk : ℕ → PParabolic.Space 1 → ℝ := fun k =>
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k) G
  have hFcompact : HasCompactSupport F := by
    let K : Set (PParabolic.Space 1) := Set.pi Set.univ (fun _ : Fin 1 => Icc a b)
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hDK : D ⊆ K := by
      intro x hx i hi
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst i
      rw [hD] at hx
      exact Ioo_subset_Icc_self hx
    have hsupport : Function.support F ⊆ K := by
      intro x hx
      have hne : F x ≠ 0 := Function.mem_support.mp hx
      have hxD : x ∈ D := by
        by_contra hnot
        exact hne (by simp [F, hnot])
      exact hDK hxD
    refine HasCompactSupport.intro hK ?_
    intro x hx
    apply Function.notMem_support.mp
    intro hs
    exact hx (hsupport hs)
  have hRadiusCont (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r F) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hFp r
  have hRadiusCompact (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
      HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r F) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1 r).convolution
      (lsmul ℝ ℝ) hFcompact
  have hRadiusDeriv (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space 1) :
      (fderiv ℝ (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r F) x) (PParabolic.FunctionSpaces.Internal.basisVec 0) =
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth r G x :=
    PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hFp (hweak 0) r x
  have hfkCont (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fk k) := by
    simpa only [fk] using hRadiusCont (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  have hfkCompact (k : ℕ) : HasCompactSupport (fk k) := by
    simpa only [fk] using hRadiusCompact (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius k)
  have hderiv (k : ℕ) (x : PParabolic.Space 1) :
      (fderiv ℝ (fk k) x) (PParabolic.FunctionSpaces.Internal.basisVec 0) = gk k x := by
    exact happrox.2.2 k x
  have hmeasF (k : ℕ) : AEStronglyMeasurable (fk k) volume :=
    (hfkCont k).continuous.aestronglyMeasurable
  have hmeasG (k : ℕ) : AEStronglyMeasurable (gk k) volume :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hGp _).continuous.aestronglyMeasurable
  have hnormF_p : Tendsto (fun k => eLpNorm (fk k) p.q volume) atTop
      (𝓝 (eLpNorm F p.q volume)) :=
    Wiener.tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
      hmeasF hFp.aestronglyMeasurable hFp.eLpNorm_ne_top happrox.1
  have hnormF_2 : Tendsto (fun k => eLpNorm (fk k) 2 volume) atTop
      (𝓝 (eLpNorm F 2 volume)) := by
    have happrox2 := happrox.2.1
    exact Wiener.tendsto_eLpNorm_of_tendsto_sub (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      hmeasF hF2.aestronglyMeasurable hF2.eLpNorm_ne_top happrox2
  have hnormG_p : Tendsto (fun k => eLpNorm (gk k) p.q volume) atTop
      (𝓝 (eLpNorm G p.q volume)) := by
    have hconvG : Tendsto (fun k => eLpNorm (fun x => gk k x - G x) p.q volume)
        atTop (𝓝 0) :=
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hGp
    exact Wiener.tendsto_eLpNorm_of_tendsto_sub (inferInstance : Fact (1 ≤ p.q)).out
      hmeasG hGp.aestronglyMeasurable hGp.eLpNorm_ne_top hconvG
  have hnormG_p' : Tendsto (fun k => eLpNorm' (gk k) p.val volume) atTop
      (𝓝 (eLpNorm' G p.val volume)) := by
    have hpq0 : p.q ≠ 0 := by
      simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos]
    have hpqtop : p.q ≠ ⊤ := by
      rw [PParabolic.Exponent.q]
      exact ENNReal.ofReal_ne_top
    simpa only [fun k => eLpNorm_eq_eLpNorm' hpq0 hpqtop (hmeasG k),
      eLpNorm_eq_eLpNorm' hpq0 hpqtop hGp.aestronglyMeasurable, p.q_toReal] using hnormG_p
  have hnormF_2' : Tendsto (fun k => eLpNorm' (fk k) (2 : ℝ) volume) atTop
      (𝓝 (eLpNorm' F 2 volume)) := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have h2real : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [fun k => eLpNorm_eq_eLpNorm' h2ne0 h2top (hmeasF k),
      eLpNorm_eq_eLpNorm' h2ne0 h2top hF2.aestronglyMeasurable, h2real] using hnormF_2
  have hA(k : ℕ) : (∫⁻ x, ‖gk k x‖ₑ ^ p.val) =
      eLpNorm' (gk k) p.val volume ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have hA0 : (∫⁻ x, ‖G x‖ₑ ^ p.val) = eLpNorm' G p.val volume ^ p.val :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
  have hB(k : ℕ) : (∫⁻ x, ‖fk k x‖ₑ ^ (2 : ℝ)) =
      eLpNorm' (fk k) 2 volume ^ (2 : ℝ) :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)
  have hB0 : (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)) =
      eLpNorm' F 2 volume ^ (2 : ℝ) :=
    lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)
  have hA_tendsto : Tendsto (fun k => ∫⁻ x, ‖gk k x‖ₑ ^ p.val) atTop
      (𝓝 (∫⁻ x, ‖G x‖ₑ ^ p.val)) := by
    simpa only [hA, hA0] using hnormG_p'.ennrpow_const p.val
  have hB_tendsto : Tendsto (fun k => ∫⁻ x, ‖fk k x‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ))) := by
    simpa only [hB, hB0] using hnormF_2'.ennrpow_const (2 : ℝ)
  have hpq0 : p.q ≠ 0 := by
    simp [PParabolic.Exponent.q, ENNReal.ofReal_eq_zero, not_le.mpr p.pos]
  have hpqtop : p.q ≠ ⊤ := by
    rw [PParabolic.Exponent.q]
    exact ENNReal.ofReal_ne_top
  have hA0finite : (∫⁻ x, ‖G x‖ₑ ^ p.val) < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      hpq0 hpqtop hGp.eLpNorm_lt_top
    simpa only [p.q_toReal] using ht
  have hB0finite : (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)) < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hF2.eLpNorm_lt_top
    have h2real : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simpa only [h2real] using ht
  have hcne : ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  have hcoefAne : (ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
      (∫⁻ x, ‖G x‖ₑ ^ p.val)) ≠ ⊤ :=
    ENNReal.mul_ne_top hcne (ne_of_lt hA0finite)
  have hBpowne : (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)) ^ p.val ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg p.pos.le (ne_of_lt hB0finite)
  let Cseq : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
      (∫⁻ x, ‖gk k x‖ₑ ^ p.val) *
      (∫⁻ x, ‖fk k x‖ₑ ^ (2 : ℝ)) ^ p.val
  let C : ℝ≥0∞ := ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
      (∫⁻ x, ‖G x‖ₑ ^ p.val) *
      (∫⁻ x, ‖F x‖ₑ ^ (2 : ℝ)) ^ p.val
  have hBpow_tendsto := hB_tendsto.ennrpow_const p.val
  have hC_tendsto : Tendsto Cseq atTop (𝓝 C) := by
    dsimp [Cseq, C]
    apply ENNReal.Tendsto.mul
    · exact ENNReal.Tendsto.const_mul hA_tendsto
        (Or.inr hcne)
    · exact Or.inr hBpowne
    · exact hBpow_tendsto
    · exact Or.inr hcoefAne
  have hbound (k : ℕ) : (∫⁻ x, ‖fk k x‖ₑ ^ s) ≤ Cseq k := by
    have hsmooth := Wiener.one_dimensional_smooth_space_estimate p (fk k)
      (hfkCont k) (hfkCompact k)
    have hderivIntegral : (∫⁻ x, ‖(fderiv ℝ (fk k) x) (PParabolic.FunctionSpaces.Internal.basisVec 0)‖ₑ ^ p.val) =
        ∫⁻ x, ‖gk k x‖ₑ ^ p.val := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      rw [hderiv]
    simpa only [s, Cseq, hderivIntegral] using hsmooth
  have hmeasure : TendstoInMeasure volume fk atTop F :=
    tendstoInMeasure_of_tendsto_eLpNorm
      (ENNReal.ofReal_pos.mpr p.pos).ne' happrox.1
  obtain ⟨σ, hσ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hfatou : (∫⁻ x, ‖F x‖ₑ ^ s) ≤ C := by
    calc
      _ = ∫⁻ x, liminf (fun k => ‖fk (σ k) x‖ₑ ^ s) atTop := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        exact ((hx.enorm).ennrpow_const s).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, ‖fk (σ k) x‖ₑ ^ s) atTop :=
        lintegral_liminf_le' (fun k =>
          ((ENNReal.continuous_rpow_const (y := s)).measurable.comp
            ((hfkCont (σ k)).continuous.enorm.measurable)).aemeasurable)
      _ ≤ liminf (fun k => Cseq (σ k)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => hbound (σ k))
      _ = C := (hC_tendsto.comp hσ.tendsto_atTop).liminf_eq
  have hsource : (∫⁻ x in D, ‖u.toW1pFunction.toFun x‖ₑ ^ s) ≤
      ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val *
        (∫⁻ x in D, ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) *
        (∫⁻ x in D, ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) ^ p.val := by
    simpa only [s, C, F, G,
      Wiener.lintegral_moment_indicator hDmeas u.toW1pFunction.toFun (3 * p.val)
        (mul_pos (by norm_num) p.pos),
      Wiener.lintegral_moment_indicator hDmeas (fun x => u.toW1pFunction.grad x 0)
        p.val p.pos,
      Wiener.lintegral_moment_indicator hDmeas u.toW1pFunction.toFun 2
        (by norm_num : (0 : ℝ) < 2)] using hfatou
  have hAfinite : (∫⁻ x in D, ‖u.toW1pFunction.grad x 0‖ₑ ^ p.val) < ⊤ := by
    rw [← Wiener.lintegral_moment_indicator hDmeas
      (fun x => u.toW1pFunction.grad x 0) p.val p.pos]
    simpa only [G] using hA0finite
  have hBfinite : (∫⁻ x in D, ‖u.toW1pFunction.toFun x‖ₑ ^ (2 : ℝ)) < ⊤ := by
    rw [← Wiener.lintegral_moment_indicator hDmeas u.toW1pFunction.toFun 2
      (by norm_num : (0 : ℝ) < 2)]
    simpa only [F] using hB0finite
  have hCfinite : ENNReal.ofReal (1 + 2 / p.conjugate) ^ p.val < ⊤ := by
    exact (lt_top_iff_ne_top).2 hcne
  have hLfinite : (∫⁻ x in D, ‖u.toW1pFunction.toFun x‖ₑ ^ s) < ⊤ := by
    exact lt_of_le_of_lt hsource (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hCfinite hAfinite)
      (ENNReal.rpow_lt_top_of_nonneg p.pos.le (ne_of_lt hBfinite)))
  refine ⟨?_, ?_⟩
  · refine ⟨hFp, ?_⟩
    refine ⟨hGvec, ?_⟩
    exact ⟨hweak, hF2⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro ι l r hr
      have hFconv : Tendsto (fun i => eLpNorm
          (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i) F x - F x) p.q volume)
          l (𝓝 0) := by
        simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.smooth] using
          PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub
            p hFp
            (fun i => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel 1 (r i)).continuous)
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1 (r i))
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg 1 (r i))
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel 1 (r i))
            hr
            (fun i x hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero
              (r i) hx)
      let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
      have hpTwo : pTwo.q = 2 := by simp [pTwo, PParabolic.Exponent.q]
      have hF2pTwo : MemLp F pTwo.q volume := by
        simpa only [hpTwo] using hF2
      have hF2convQ : Tendsto (fun i => eLpNorm
          (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i) F x - F x) pTwo.q volume)
          l (𝓝 0) := by
        simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.smooth] using
          PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub
            pTwo hF2pTwo
            (fun i => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel 1 (r i)).continuous)
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1 (r i))
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg 1 (r i))
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel 1 (r i))
            hr
            (fun i x hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero
              (r i) hx)
      have hF2conv : Tendsto (fun i => eLpNorm
          (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i) F x - F x) 2 volume)
          l (𝓝 0) := by
        simpa only [hpTwo] using hF2convQ
      have hGconv : Tendsto (fun i => eLpNorm
          (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r i) G x - G x) p.q volume)
          l (𝓝 0) := by
        simpa only [PParabolic.Analysis.Internal.SpatialLpMollification.smooth] using
          PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub
            p hGp
            (fun i => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel 1 (r i)).continuous)
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel 1 (r i))
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg 1 (r i))
            (fun i => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel 1 (r i))
            hr
            (fun i x hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero
              (r i) hx)
      exact ⟨hFconv, hF2conv, hGconv⟩
    · refine ⟨happrox.1, ?_⟩
      refine ⟨happrox.2.1, ?_⟩
      refine ⟨PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_smooth_sub p hGp, ?_⟩
      refine ⟨?_, ?_⟩
      · intro r
        exact ⟨hRadiusCont r, hRadiusCompact r, hRadiusDeriv r⟩
      · intro k
        refine ⟨?_, ?_⟩
        · simpa only [fk, F] using hfkCont k
        · refine ⟨?_, ?_⟩
          · simpa only [fk, F] using hfkCompact k
          · intro x
            exact hderiv k x
  · refine ⟨?_, ?_⟩
    · intro f hf hfc x
      exact ⟨PParabolic.Regularity.Internal.one_dimensional_smooth_compact_fundamental_theorem_bound p f hf hfc x,
        PParabolic.Regularity.Internal.one_dimensional_smooth_compact_middle_holder_bound p f hf,
        Wiener.one_dimensional_smooth_compact_holder_bound p f hf hfc x⟩
    · refine ⟨?_, ?_⟩
      · refine ⟨hsource, ?_⟩
        refine ⟨hAfinite, ?_⟩
        exact ⟨hBfinite, hLfinite⟩
      · refine ⟨?_, ?_⟩
        · exact PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_pointwise_holder a b p D hD u hL2
        · refine ⟨?_, ?_⟩
          · exact PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_approximants hDmeas p u
          · obtain ⟨σ, hσ, hanti, hradius, hnormGσ, hnormFσ,
                hae, hseqP, hseq2, hseqG⟩ :=
              PParabolic.Regularity.Internal.w10p_one_dimensional_zero_extension_mollifier_subsequence
                hDmeas p u hL2
            refine ⟨σ, hσ, hanti, hradius, ?_, ?_, hae, hseqP, hseq2, hseqG⟩
            · simpa only [gk, G] using hnormGσ
            · simpa only [fk, F] using hnormFσ


end Wiener
end

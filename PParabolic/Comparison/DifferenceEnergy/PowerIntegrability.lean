/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.Quotient
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- A bounded nonnegative L2 value has every power at least one in L2,
without a finite-measure hypothesis. -/
theorem _root_.PParabolic.Comparison.Internal.memLp_two_bounded_power {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w : α → ℝ} (hw : MemLp w 2 μ)
    {A r : ℝ} (hr : 1 ≤ r) (hb : ∀ᵐ y ∂μ, 0 ≤ w y ∧ w y ≤ A) :
    MemLp (fun y => (w y)^r) 2 μ := by
  have hm := (Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp_aestronglyMeasurable hw.aestronglyMeasurable
  apply (hw.abs.const_mul ((max 1 A)^(r-1))).mono' hm
  filter_upwards [hb] with y hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
  change (w y)^r ≤ (max 1 A)^(r-1)*|w y|
  rw [abs_of_nonneg hy.1]
  have he : (w y)^r = (w y)*(w y)^(r-1) := by
    have h := Real.rpow_add_of_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 1)
      (by linarith : 0 ≤ r-1)
    rw [show (1:ℝ)+(r-1)=r by ring,Real.rpow_one] at h
    exact h
  rw [he,mul_comm ((max 1 A)^(r-1))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy.1 (hy.2.trans (le_max_right 1 A)) (by linarith)) hy.1

/-- Both nonlinear primitive pairings are absolutely integrable on the actual
product space, from L2 and an actual range bound. -/
theorem _root_.PParabolic.Comparison.Internal.integrable_power_pairings {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w q e de : α → ℝ} (hw : MemLp w 2 μ)
    (hq : MemLp q 2 μ) {A ell B C : ℝ} (hell : 2 ≤ ell)
    (hb : ∀ᵐ y ∂μ, 0 ≤ w y ∧ w y ≤ A)
    (he : AEStronglyMeasurable e μ) (hde : AEStronglyMeasurable de μ)
    (heB : ∀ᵐ y ∂μ, ‖e y‖ ≤ B) (hdeC : ∀ᵐ y ∂μ, ‖de y‖ ≤ C) :
    Integrable (fun y => q y * (ell*(w y)^(ell-1)) * e y) μ ∧
    Integrable (fun y => (w y)^ell * de y) μ := by
  have hp := PParabolic.Comparison.Internal.memLp_two_bounded_power μ hw (by linarith : 1 ≤ ell-1) hb
  have hqp := hq.integrable_mul (hp.const_mul ell)
  refine ⟨hqp.mul_bdd he heB,?_⟩
  have hwp := hw.integrable_mul hp
  have hpow : Integrable (fun y => (w y)^ell) μ := by
    apply hwp.congr
    filter_upwards [hb] with y hy
    have h := Real.rpow_add_of_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 1)
      (by linarith : 0 ≤ ell-1)
    rw [show (1:ℝ)+(ell-1)=ell by ring,Real.rpow_one] at h
    exact h.symm
  exact hpow.mul_bdd hde hdeC

/-- Actual raw averaging retains product L2 on arbitrary spatial domains. -/
theorem _root_.PParabolic.Comparison.Internal.memLp_two_raw_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α × ℝ → ℝ}
    (hf : MemLp f 2 (μ.prod volume)) {h : ℝ} (hh : 0 < h) :
    MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (y.1,r)) y.2) 2 (μ.prod volume) := by
  let p : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hp : p.q = 2 := by norm_num [p,PParabolic.Exponent.q]
  have hf' : MemLp f p.q (μ.prod volume) := by rw [hp];exact hf
  simpa only [hp] using PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μ p hf' hh
end Wiener

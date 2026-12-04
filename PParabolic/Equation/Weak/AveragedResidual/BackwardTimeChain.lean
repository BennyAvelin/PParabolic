/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
public import PParabolic.Equation.Weak.AveragedResidual.TimeEndpoints
public import PParabolic.Equation.Weak.Testing.ScalarPrimitive
public import PParabolic.Equation.Weak.TruncatedEnergy
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! The scalar distributional time identity of the actual capped backward
Steklov test. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

/-- The actual backward mean is the primitive of its backward difference. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub_eq_integral (p : PParabolic.Exponent) {f : ℝ → ℝ}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f b-PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a =
      h⁻¹*∫ t in a..b, f t-f (t-h) := by
  let fr : ℝ → ℝ := fun r => f (-r)
  have hfr : MemLp fr p.q volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_sub_eq_integral (hfr.locallyIntegrable Fact.out) hh (-b) (-a)
  have hi : (∫ r in -b..-a, fr (r+h)-fr r) =
      -(∫ t in a..b, f t-f (t-h)) := by
    rw [← intervalIntegral.integral_comp_neg (a := a) (b := b)
      (fun r => fr (r+h)-fr r),← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [fr]
    rw [neg_neg,show -(-t+h) = t-h by ring]
    ring
  have hleft : PParabolic.Analysis.Internal.movingTimeAverage h fr (-a)-PParabolic.Analysis.Internal.movingTimeAverage h fr (-b) =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a-PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f b := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected,PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected]
  rw [hleft,smul_eq_mul,hi,mul_neg] at he
  linarith only [he]

/-- Backward regularization gives actual absolute continuity on every finite
interval, without a derivative or time trace premise on the original data. -/
private theorem absolutelyContinuousOnInterval_backwardTimeAverage (p : PParabolic.Exponent) {f : ℝ → ℝ}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f) a b := by
  have hi (r s : ℝ) : IntervalIntegrable f volume r s :=
    intervalIntegrable_iff.mpr (((hf.locallyIntegrable Fact.out).integrableOn_isCompact
      isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hs : IntervalIntegrable (fun t => f (t-h)) volume a b := by
    simpa only [neg_neg,← sub_eq_add_neg,sub_neg_eq_add,sub_add_cancel] using
      (hi (a+(-h)) (b+(-h))).comp_add_right (-h)
  have hdiff := (hi a b).sub hs
  have hP := (hdiff.absolutelyContinuousOnInterval_intervalIntegral
    (left_mem_uIcc : a ∈ uIcc a b)).const_mul h⁻¹
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a) a b :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a)).contDiffOn.absolutelyContinuousOnInterval
  have heq : (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a+
      h⁻¹*∫ r in a..t, f r-f (r-h)) = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f := by
    funext t
    have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub_eq_integral p hf hh a t
    linarith only [he]
  exact heq ▸ hc.fun_add hP

/-- The actual capped positive part of a backward mean is absolutely continuous.
This uses its literal Lipschitz map, including both corner levels. -/
private theorem absolutelyContinuousOnInterval_capped_backward_test
    (p : PParabolic.Exponent) {f : ℝ → ℝ} (hf : MemLp f p.q volume)
    {h : ℝ} (hh : 0 < h) (k a b : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) :
    AbsolutelyContinuousOnInterval
      (fun t => η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)) a b := by
  have hbar := absolutelyContinuousOnInterval_backwardTimeAverage p hf hh a b
  have hcap := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.absolutelyContinuousOnInterval_comp_lipschitzOn hbar
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).lipschitzOnWith
  exact hη.contDiffOn.absolutelyContinuousOnInterval.fun_mul hcap

/-- The scalar distributional time identity for the source test, with genuine
integrability of its derivative. The derivative is of this SAME capped test. -/
private theorem capped_backward_test_time_identity
    (p : PParabolic.Exponent) {f : ℝ → ℝ} (hf : MemLp f p.q volume)
    {h : ℝ} (hh : 0 < h) (k a b : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    let q := fun t => η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)
    IntervalIntegrable (deriv q) volume a b ∧
    IntervalIntegrable (fun t => deriv q t*φ t) volume a b ∧
    (∫ t in a..b, q t*deriv φ t) = -(∫ t in a..b, deriv q t*φ t) := by
  dsimp only
  have hq := absolutelyContinuousOnInterval_capped_backward_test p hf hh k a b η hη
  refine ⟨hq.intervalIntegrable_deriv,
    hq.intervalIntegrable_deriv.mul_continuousOn hφ.continuous.continuousOn,?_⟩
  have he := hq.integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval
  simpa only [hφa,hφb,mul_zero,sub_self,zero_sub] using he

/-- Pairing the derivative of the SAME capped test with the actual backward
mean yields the capped-energy cutoff term. This keeps the time integration by
parts separate from spatial smoothing and assumes no derivative of f. -/
private theorem integral_backward_capped_test_temporal
    (p : PParabolic.Exponent) {f : ℝ → ℝ} (hf : MemLp f p.q volume)
    {h : ℝ} (hh : 0 < h) (k a b : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hηa : η a = 0) (hηb : η b = 0) :
    let q := fun t => η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)
    IntervalIntegrable (fun t => -(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*deriv q t) volume a b ∧
    (∫ t in a..b, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*deriv q t) =
      -(∫ t in a..b, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*deriv η t) := by
  dsimp only
  let q := fun t => η t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)
  have hbar := absolutelyContinuousOnInterval_backwardTimeAverage p hf hh a b
  have hq := absolutelyContinuousOnInterval_capped_backward_test p hf hh k a b η hη
  have he := hbar.integral_mul_deriv_eq_deriv_mul hq
  have hqa : q a = 0 := by dsimp only [q]; rw [hηa,zero_mul]
  have hqb : q b = 0 := by dsimp only [q]; rw [hηb,zero_mul]
  change (∫ t in a..b, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t*deriv q t) =
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f b*q b-PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f a*q a-
      ∫ t in a..b, deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f) t*q t at he
  rw [hqa,hqb,mul_zero,mul_zero,sub_self,zero_sub] at he
  have hder : (∫ t in a..b, deriv (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f) t*q t) =
      ∫ t in a..b, h⁻¹*(f t-f (t-h))*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*η t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_backwardTimeAverage p hf hh] with t ht _
    rw [ht.deriv]
    dsimp only [q,smul_eq_mul]
    ring
  have hc := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.integral_backward_capped_time p hf η hη k a b h hh
  rw [hηa,hηb,mul_zero,mul_zero,sub_self,zero_sub] at hc
  refine ⟨?_,?_⟩
  · have hi := hq.intervalIntegrable_deriv.mul_continuousOn
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_backwardTimeAverage p hf hh).neg.continuousOn)
    simpa only [Pi.neg_apply,mul_comm] using hi
  · change (∫ t in a..b, -(PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)*deriv q t) = _
    simp_rw [neg_mul]
    rw [intervalIntegral.integral_neg,he,neg_neg,hder,hc]

end Wiener.LocalEnergy.Weak.Testing

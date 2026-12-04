/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PParabolic.Equation.ExplicitSolutions.BottomPowerCalculus
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
public import PParabolic.Analysis.Geometry.ComparisonTopology
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

@[expose] def _root_.PParabolic.Equation.Internal.Comparison.lateralTimeBarrier {n : ℕ} (b : PParabolic.Space n → ℝ)
    (c ε A L t0 : ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  c + ε + A * b z.1 + L * |z.2 - t0|

theorem _root_.PParabolic.Equation.Internal.Comparison.absolute_time_kink_integration_by_parts (t0 : ℝ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun t => |t-t0| * deriv φ t) ∧
    Integrable (fun t => (if t < t0 then (-1 : ℝ) else 1) * φ t) ∧
    (∫ t, |t-t0| * deriv φ t) =
      -(∫ t, (if t < t0 then (-1 : ℝ) else 1) * φ t) := by
  let f := fun t : ℝ => |t-t0| * deriv φ t
  let s := fun t : ℝ => (if t < t0 then (-1 : ℝ) else 1) * φ t
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hder : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hf : Integrable f := by
    have hi : Integrable (fun t : ℝ => |t-t0| * deriv φ t) :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).mul hder
        |>.integrable_of_hasCompactSupport (hc.deriv.mul_left)
    simpa [f] using hi
  have hφint : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  have hs : Integrable s := by
    have hstep : Measurable (fun t : ℝ => (if t < t0 then (-1 : ℝ) else 1)) := by
      exact measurable_const.ite measurableSet_Iio measurable_const
    have hm : AEStronglyMeasurable s volume := by
      exact (hstep.mul hφ.continuous.measurable).aestronglyMeasurable
    have hdom : ∀ᵐ t ∂volume, ‖s t‖ ≤ ‖φ t‖ := by
      filter_upwards [] with t
      by_cases hlt : t < t0 <;> simp [s, hlt]
    have hn := hφint.norm.mono' hm hdom
    exact hn
  have hleft : IntegrableOn (fun t : ℝ => (t0-t) * deriv φ t) (Iic t0) := by
    have hh : Integrable (fun t : ℝ => (t0-t) * deriv φ t) :=
      ((continuous_const.sub continuous_id).mul hder).integrable_of_hasCompactSupport
        hc.deriv.mul_left
    exact hh.integrableOn
  have hright : IntegrableOn (fun t : ℝ => (t-t0) * deriv φ t) (Ioi t0) := by
    have hh : Integrable (fun t : ℝ => (t-t0) * deriv φ t) :=
      ((continuous_id.sub continuous_const).mul hder).integrable_of_hasCompactSupport
        hc.deriv.mul_left
    exact hh.integrableOn
  have hz : Tendsto (fun t : ℝ => (t0-t)*φ t) (𝓝[<] t0) (𝓝 0) := by
    have hprod : Continuous (fun t : ℝ => (t0-t)*φ t) :=
      (continuous_const : Continuous fun _ : ℝ => t0).sub continuous_id |>.mul hφ.continuous
    have hh := hprod.continuousAt (x := t0)
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : Tendsto (fun t : ℝ => (t0-t)*φ t) atBot (𝓝 0) := by
    obtain ⟨m, hm⟩ := hc.isCompact.bddBelow
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot m] with t ht
    have hzero : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun hs => (not_le_of_gt ht) (hm hs))
    simp [hzero]
  have hvleft : IntegrableOn ((fun _ : ℝ => (-1 : ℝ)) * φ) (Iic t0) := by
    have h := hφint.integrableOn.neg.mono_set (subset_univ (Iic t0))
    convert h using 1
    ext t
    simp [Pi.mul_apply]
  have hl := integral_Iic_mul_deriv_eq_deriv_mul
    (fun t _ => (hasDerivAt_const t t0).sub (hasDerivAt_id t))
    (fun t _ => (hφ1.differentiable one_ne_zero t).hasDerivAt)
    hleft (by simpa only [zero_sub] using hvleft)
    hz hbot
  have hrightz : Tendsto (fun t : ℝ => (t-t0)*φ t) (𝓝[>] t0) (𝓝 0) := by
    have hprod : Continuous (fun t : ℝ => (t-t0)*φ t) :=
      continuous_id.sub (continuous_const : Continuous fun _ : ℝ => t0) |>.mul hφ.continuous
    have hh := hprod.continuousAt (x := t0)
    simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  have htop : Tendsto (fun t : ℝ => (t-t0)*φ t) atTop (𝓝 0) := by
    obtain ⟨m, hm⟩ := hc.isCompact.bddAbove
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop m] with t ht
    have hzero : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun hs => (not_le_of_gt ht) (hm hs))
    simp [hzero]
  have hvright : IntegrableOn ((fun _ : ℝ => (1 : ℝ)) * φ) (Ioi t0) := by
    have h := hφint.integrableOn.mono_set (subset_univ (Ioi t0))
    convert h using 1
    ext t
    simp [Pi.mul_apply]
  have hr := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => (hasDerivAt_id t).sub_const t0)
    (fun t _ => (hφ1.differentiable one_ne_zero t).hasDerivAt)
    hright hvright hrightz htop
  have hfsum := intervalIntegral.integral_Iic_add_Ioi (f := f) (b := t0)
    hf.integrableOn hf.integrableOn
  have hleftf : (∫ t in Iic t0, f t) = ∫ t in Iic t0, (t0-t)*deriv φ t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    change t ≤ t0 at ht
    simp [f, abs_of_nonpos (sub_nonpos.mpr ht)]
  have hrightf : (∫ t in Ioi t0, f t) = ∫ t in Ioi t0, (t-t0)*deriv φ t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change t0 < t at ht
    simp [f, abs_of_pos (sub_pos.mpr ht)]
  have hssum := intervalIntegral.integral_Iio_add_Ici (f := s) (b := t0)
    hs.integrableOn hs.integrableOn
  have hsleft : (∫ t in Iio t0, s t) = -(∫ t in Iio t0, φ t) := by
    rw [← integral_neg]
    change (∫ t, s t ∂volume.restrict (Iio t0)) =
      ∫ t, (-φ t) ∂volume.restrict (Iio t0)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    change t < t0 at ht
    simp [s, ht]
  have hsright : (∫ t in Ici t0, s t) = ∫ t in Ici t0, φ t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change t0 ≤ t at ht
    simp [s, not_lt.mpr ht]
  have hl' : (∫ t in Iic t0, (t0-t)*deriv φ t) = ∫ t in Iic t0, φ t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, Pi.mul_apply, one_mul, neg_one_mul,
      integral_neg, neg_zero, neg_neg] using hl
  have hr' : (∫ t in Ioi t0, (t-t0)*deriv φ t) = -(∫ t in Ioi t0, φ t) := by
    simpa using hr
  rw [← hfsum, hleftf, hrightf, hl', hr']
  rw [hsleft, hsright] at hssum
  rw [← integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi] at hssum
  refine ⟨hf, hs, ?_⟩
  linarith [hssum]

end Wiener.Comparison

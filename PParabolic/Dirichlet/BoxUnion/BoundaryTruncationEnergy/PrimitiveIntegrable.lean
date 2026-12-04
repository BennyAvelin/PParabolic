/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PrimitiveLimit
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A bounded continuous slope has an integrable weighted primitive when
its input times the weight is integrable. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.weighted_primitive_integrable
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s weight : α → ℝ)
    (hs : Measurable s) (hw : Measurable weight)
    (hdom : Integrable (fun x => |weight x| * |s x|) μ)
    (h : ℝ → ℝ) (hc : Continuous h) (C : ℝ) (hC : ∀ r, |h r| ≤ C) :
    Integrable (fun x => weight x * (∫ r in (0 : ℝ)..s x, h r)) μ := by
  let H : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, h r
  have hd (t : ℝ) : HasDerivAt H (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : AEStronglyMeasurable (fun x => weight x * H (s x)) μ :=
    (hw.mul (hH.measurable.comp hs)).aestronglyMeasurable
  have hb (t : ℝ) : |H t| ≤ C * |t| := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := C) (f := h)
      (fun r _ => by simpa only [Real.norm_eq_abs] using hC r)
    simpa only [H, Real.norm_eq_abs, sub_zero] using hh
  apply (hdom.const_mul C).mono' hm
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul]
  have hw0 := abs_nonneg (weight x)
  have ht := mul_le_mul_of_nonneg_left (hb (s x)) hw0
  nlinarith

/-- Both exact weighted entropy primitives are integrable and converge over
all positive smoothing parameters for measurable source values. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_weighted_measurable_limit
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s weight : α → ℝ)
    (hs : Measurable s) (hw : Measurable weight)
    (hdom : Integrable (fun x => |weight x| * |s x|) μ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)) μ ∧
    (∀ δ : ℝ, 0 < δ → Integrable (fun x => weight x *
      (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) μ) ∧
    Tendsto (fun δ : ℝ => ∫ x, weight x *
      (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) ∂μ)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x, weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) ∂μ)) := by
  have hb : Integrable (fun x => weight x * (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)) μ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.weighted_primitive_integrable μ s weight hs hw hdom (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε)
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_lipschitz hε).1.continuous 1 (fun r => (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε r).2.2)
  have ha : ∀ δ : ℝ, 0 < δ → Integrable (fun x => weight x *
      (∫ r in (0 : ℝ)..s x, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) μ := by
    intro δ hδ
    apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.weighted_primitive_integrable μ s weight hs hw hdom (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).1.continuous (1 + 4 * δ / ε)
    intro r
    have happrox := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.2.2 r
    have hcap := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε r).2.2
    have ht := abs_add_le (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r) (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r)
    have he : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r - PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r =
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r := sub_add_cancel _ _
    rw [he] at ht
    exact le_trans ht (add_le_add happrox hcap) |>.trans_eq (add_comm _ _)
  exact ⟨hb, ha, (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_primitive_weighted_integral_limit μ s weight hε hdom hb ha).2⟩

end Wiener.Resolutivity.Dirichlet
end

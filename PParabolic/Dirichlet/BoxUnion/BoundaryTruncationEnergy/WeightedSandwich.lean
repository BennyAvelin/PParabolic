/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PrimitiveSandwich
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open MeasureTheory
namespace Wiener.Resolutivity.Dirichlet

/-- The convexity sandwich after a nonnegative weight and a positive time step. -/
private theorem weighted_primitive_quotient_sandwich (h : ℝ → ℝ) (hc : Continuous h)
    (hm : Monotone h) (r s weight step : ℝ) (hw : 0 ≤ weight) (ht : 0 < step) :
    weight * (h r * (s-r)) / step ≤
        weight * ((∫ x in (0 : ℝ)..s, h x) - (∫ x in (0 : ℝ)..r, h x)) / step ∧
    weight * ((∫ x in (0 : ℝ)..s, h x) - (∫ x in (0 : ℝ)..r, h x)) / step ≤
        weight * (h s * (s-r)) / step := by
  obtain ⟨hl, hu⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.monotone_primitive_sandwich h hc hm r s
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hw) ht.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hw) ht.le⟩

/-- Integrating the weighted positive-step sandwich, whenever its three terms
are integrable, preserves both inequalities. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.integral_weighted_primitive_quotient_sandwich
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : ℝ → ℝ) (hc : Continuous h) (hm : Monotone h)
    (r s weight : α → ℝ) (step : ℝ) (ht : 0 < step)
    (hw : ∀ᵐ x ∂μ, 0 ≤ weight x)
    (hl : Integrable (fun x => weight x * (h (r x) * (s x - r x)) / step) μ)
    (hmiddle : Integrable (fun x => weight x *
      ((∫ y in (0 : ℝ)..s x, h y) - (∫ y in (0 : ℝ)..r x, h y)) / step) μ)
    (hu : Integrable (fun x => weight x * (h (s x) * (s x - r x)) / step) μ) :
    (∫ x, weight x * (h (r x) * (s x-r x)) / step ∂μ) ≤
      (∫ x, weight x * ((∫ y in (0 : ℝ)..s x, h y) -
        (∫ y in (0 : ℝ)..r x, h y)) / step ∂μ) ∧
    (∫ x, weight x * ((∫ y in (0 : ℝ)..s x, h y) -
        (∫ y in (0 : ℝ)..r x, h y)) / step ∂μ) ≤
      (∫ x, weight x * (h (s x) * (s x-r x)) / step ∂μ) := by
  have hs : ∀ᵐ x ∂μ, _ := hw.mono fun x hx =>
    Wiener.Resolutivity.Dirichlet.weighted_primitive_quotient_sandwich h hc hm (r x) (s x) (weight x) step hx ht
  exact ⟨integral_mono_ae hl hmiddle (hs.mono fun _ hx => hx.1),
    integral_mono_ae hmiddle hu (hs.mono fun _ hx => hx.2)⟩

end Wiener.Resolutivity.Dirichlet
end

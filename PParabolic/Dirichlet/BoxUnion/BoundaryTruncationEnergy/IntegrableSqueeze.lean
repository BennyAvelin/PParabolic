/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Filter MeasureTheory
namespace Wiener.Resolutivity.Dirichlet

/-- A measurable function squeezed between two integrable real functions is
integrable, and integration preserves both inequalities. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integrable_squeeze {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → ℝ) (hf : Integrable f μ) (hh : Integrable h μ)
    (hg : AEStronglyMeasurable g μ) (hs : ∀ᵐ x ∂μ, f x ≤ g x ∧ g x ≤ h x) :
    Integrable g μ ∧ (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) ∧
      (∫ x, g x ∂μ) ≤ (∫ x, h x ∂μ) := by
  have hgint : Integrable g μ := by
    apply (hf.norm.add hh.norm).mono' hg
    filter_upwards [hs] with x hx
    simp only [Real.norm_eq_abs, Pi.add_apply]
    have hf1 := neg_abs_le (f x)
    have hh1 := le_abs_self (h x)
    have ha := abs_nonneg (f x)
    have hb := abs_nonneg (h x)
    apply abs_le.mpr
    constructor <;> linarith
  exact ⟨hgint, integral_mono_ae hf hgint (hs.mono fun _ hx => hx.1),
    integral_mono_ae hgint hh (hs.mono fun _ hx => hx.2)⟩

end Wiener.Resolutivity.Dirichlet
end
